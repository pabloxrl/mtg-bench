#!/usr/bin/env python3
"""Merge allowlisted Symphony work after local checks, without a CI dependency."""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import re
import shutil
import stat
import sys
from pathlib import Path
import subprocess
import tempfile
import time

REPO = "pabloxrl/mtg-bench"
IDENTITY = "pabloxrl <3399745+pabloxrl@users.noreply.github.com>"
OPERATOR_LABEL = "needs-operator"


class RepairNeeded(ValueError):
    """Existing acceptance can be completed by refreshing the candidate."""


def run(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True, stderr=subprocess.STDOUT).strip()


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"Expected a regular file: {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    digest(path)
    return json.loads(path.read_text())


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def validation_environment():
    """Build tools receive platform/tool locations, never controller credentials."""
    allowed = {"HOME", "PATH", "TMPDIR", "TMP", "TEMP", "USER", "LOGNAME", "LANG",
               "LC_ALL", "LC_CTYPE", "CARGO_HOME", "RUSTUP_HOME", "OPAMROOT", "OPAMSWITCH",
               "SSL_CERT_FILE", "SSL_CERT_DIR", "SYSTEMROOT"}
    return {name: value for name, value in os.environ.items() if name in allowed}


def gh(endpoint, *args):
    return json.loads(run("gh", "api", f"repos/{REPO}/{endpoint}", *args))


def issue_revision(issue):
    record = gh(f"issues/{issue}")
    comments = json.loads(run("gh", "api", "--paginate", "--slurp", f"repos/{REPO}/issues/{issue}/comments"))
    # Only the single explicitly marked operational workpad is mutable status.
    notes = [c for page in comments for c in page]
    workpads = [c for c in notes if c["body"].startswith("<!-- nv-symphony-workpad -->")]
    if len(workpads) > 1:
        raise ValueError("More than one workpad; cannot distinguish acceptance from status")
    value = {"title": record["title"], "body": record["body"],
             "comments": [{"id": c["id"], "body": c["body"]} for c in notes if c not in workpads]}
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def snapshot_contract(snapshot):
    checksums = read(snapshot / "inputs.sha256.json")
    required = {"worker.py", "coordinator.py", "symphony.toml", "WORKFLOW.md", "manifest.json", "review.md"}
    if set(checksums) != required or any(digest(snapshot / name) != checksum for name, checksum in checksums.items()):
        raise ValueError("Symphony snapshot checksums do not match")
    manifest = read(snapshot / "manifest.json")
    project = manifest["project"]
    if project["tracker"]["project"] != REPO or project["tracker"]["kind"] != "github" or project["base_branch"] != "main":
        raise ValueError("Snapshot is not for this repository and main branch")
    if project["verify_commands"] != ["./scripts/verify"]:
        raise ValueError("Unexpected verification contract")
    contract = {"project": project, "helper_sha256": digest(snapshot / "worker.py"),
                "upstream": manifest.get("upstream"), "policy_sha256": manifest.get("policy_sha256")}
    return manifest, hashlib.sha256(json.dumps(contract, sort_keys=True).encode()).hexdigest()


def validate_evidence(verification, review, expected):
    for value in (verification, review):
        if value.get("passed") is not True or any(value.get(k) != v for k, v in expected.items()):
            raise ValueError("Missing, failed, or stale candidate evidence")
    commands = verification.get("commands")
    if (not isinstance(commands, list) or len(commands) != 1 or not isinstance(commands[0], dict)
            or commands[0].get("command") != "./scripts/verify" or type(commands[0].get("exit_code")) is not int
            or commands[0]["exit_code"] != 0):
        raise ValueError("Verification command did not pass")
    findings = review.get("findings")
    if review.get("verdict") != "pass" or review.get("status") != "complete" or not isinstance(findings, list):
        raise ValueError("Review is incomplete or malformed")
    for item in findings:
        if not isinstance(item, dict) or set(item) != {"severity", "evidence", "description"} or item["severity"] != "advisory" or any(not isinstance(v, str) for v in item.values()):
            raise ValueError("Blocking or malformed review finding")


def validate_pr(pr, issue):
    if (pr["state"] != "open" or pr["draft"] or pr["base"]["ref"] != "main"
            or pr["base"]["repo"]["full_name"] != REPO
            or not pr["head"]["repo"] or pr["head"]["repo"]["full_name"] != REPO
            or pr["head"]["ref"] != f"agent/gh-{issue}"):
        raise ValueError("PR is not an allowed non-draft same-repository issue branch")


def evidence_for(workspace, head, base, contract):
    if run("git", "status", "--porcelain", cwd=workspace):
        raise ValueError("Worker checkout is dirty")
    if run("git", "rev-parse", "HEAD", cwd=workspace) != head:
        raise RepairNeeded("Worker checkout does not match the PR")
    evidence = workspace / ".nv-evidence"
    expected = {"head": head, "base": base, "contract_sha256": contract,
                "acceptance_sha256": digest(evidence / "acceptance.md")}
    verification, review = read(evidence / "verification.json"), read(evidence / "review.json")
    for value in (verification, review):
        if value.get("contract_sha256") != contract or value.get("acceptance_sha256") != expected["acceptance_sha256"]:
            raise ValueError("Evidence policy or acceptance changed; operator inspection required")
    try:
        validate_evidence(verification, review, expected)
    except ValueError as error:
        raise RepairNeeded(str(error)) from error
    return expected


def push_fast_forward(checkout, remote, base, head):
    run("git", "merge-base", "--is-ancestor", base, head, cwd=checkout)
    run("git", "push", f"--force-with-lease=refs/heads/main:{base}",
        remote, f"{head}:refs/heads/main", cwd=checkout)


def check_tool_tree(root):
    """Preserved relative symlinks must stay inside the copied tool, never its source."""
    if root.is_symlink() or not root.is_dir():
        raise ValueError(f"Expected a regular tool directory: {root}")
    root = root.resolve()
    for directory, dirs, files in os.walk(root, followlinks=False):
        for name in dirs + files:
            path = Path(directory) / name
            if path.is_symlink():
                if path.readlink().is_absolute() or not path.resolve().is_relative_to(root):
                    raise ValueError(f"Tool symlink escapes its snapshot: {path}")
            elif not (path.is_dir() or stat.S_ISREG(path.stat().st_mode)):
                raise ValueError(f"Unsupported special file in tool cache: {path}")


def seed_downloads(source, destination):
    """Copy only reusable inputs from the operator's cache into a fresh .tools."""
    counts = {}

    def copy(path, relative, kind):
        if not path.is_file() or path.is_symlink() or path.resolve() != path:
            return
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
        counts[kind] = counts.get(kind, 0) + 1

    refs = source / "references"
    for pattern in ("jdk-*.tar.gz", "apache-maven-*.tar.gz"):
        for path in refs.glob(pattern):
            # reference-setup verifies against the candidate's pins before extraction.
            copy(path, path.relative_to(source), "archives")
    for marker in (refs / "m2").rglob("_remote.repositories"):
        if marker.resolve() != marker or "SNAPSHOT" in marker.parent.name:
            continue
        lines = marker.read_text().splitlines()
        local = {line[:-2] for line in lines if line.endswith(">=")}
        for line in lines:
            match = re.fullmatch(r"([\w.+-]+\.(?:jar|pom|exe))>[^=]+=", line)
            if not match or match[1] in local:
                continue
            artifact = marker.parent / match[1]
            checksum = artifact.with_suffix(artifact.suffix + ".sha1")
            if not all(p.is_file() and p.resolve() == p for p in (artifact, checksum)):
                continue
            if hashlib.sha1(artifact.read_bytes()).hexdigest() != checksum.read_text().strip().lower():
                continue
            for path in (artifact, checksum, marker):
                copy(path, path.relative_to(source), "maven_files")

    bazel = source / "bazel-root/cache/repos/v1/content_addressable/sha256"
    for path in bazel.glob("*/file"):
        if path.resolve() == path and path.is_file() and digest(path) == path.parent.name:
            copy(path, path.relative_to(source), "bazel_downloads")
            for marker in path.parent.glob("id-*"):
                if re.fullmatch("id-[0-9a-f]{64}", marker.name) and not marker.is_symlink() and marker.stat().st_size == 0:
                    copy(marker, marker.relative_to(source), "bazel_ids")

    for name in ("forge", "xmage"):
        git = source.parent / "third_party" / name / ".git"
        for path in (git / "objects/pack").glob("pack-*"):
            if re.fullmatch(r"pack-[a-f0-9]{40}\.(pack|idx|promisor|rev)", path.name):
                copy(path, Path("references/git") / name / path.name, "git_files")
    return counts


def copy_tool_cache(source, checkout):
    """Snapshot an explicitly trusted installed toolchain, not candidate code/build outputs."""
    if source.is_symlink() or not source.is_dir():
        raise ValueError(f"Missing regular tool cache directory: {source}")
    source = source.resolve()
    destination = checkout / ".tools"
    if destination.exists() or destination.is_symlink():
        raise ValueError("Candidate already contains .tools; refusing to overwrite it")
    destination.mkdir()
    metadata = {"source": str(source), "files": {}}
    extractor = source / "aeneas"
    if extractor.exists() or extractor.is_symlink():
        check_tool_tree(extractor)
        target = destination / "aeneas"
        # APFS clonefile copies have independent inodes/content and avoid an 8GB copy.
        # Preserve internal relative links. Never symlink back to the worker cache.
        if sys.platform == "darwin":
            try:
                run("cp", "-cRP", str(extractor), str(target))
            except subprocess.CalledProcessError:
                if target.exists():
                    shutil.rmtree(target)
                shutil.copytree(extractor, target, symlinks=True)
        else:
            shutil.copytree(extractor, target, symlinks=True)
        check_tool_tree(target)
        metadata["aeneas_revision"] = run("git", "rev-parse", "HEAD", cwd=target)
        metadata["charon_revision"] = run("git", "rev-parse", "HEAD", cwd=target / "charon")
    # Bazel's output_user_root contains absolute paths; intentionally never copy it.
    pattern = r"bazel-[0-9]+\.[0-9]+\.[0-9]+-(?:darwin|linux)-(?:arm64|x86_64)"
    for binary in source.iterdir():
        if not re.fullmatch(pattern, binary.name):
            continue
        checksum = source / (binary.name + ".sha256")
        expected = checksum.read_text().split()[0] if not checksum.is_symlink() and checksum.is_file() else ""
        if not re.fullmatch(r"[0-9a-f]{64}", expected) or digest(binary) != expected:
            raise ValueError(f"Bazel cache checksum mismatch: {binary}")
        shutil.copy2(binary, destination / binary.name)
        shutil.copy2(checksum, destination / checksum.name)
        if digest(destination / binary.name) != expected:
            raise ValueError("Bazel changed during the cache snapshot")
        metadata["files"][binary.name] = expected
    if not any(destination.iterdir()):
        raise ValueError("Tool cache contains neither Aeneas nor a checked Bazel executable")
    metadata["downloads"] = seed_downloads(source, destination)
    return metadata


def _poll(issue, snapshot, state_dir, dry_run, tool_cache=None, reuse_tool_cache=False):
    manifest, contract = snapshot_contract(snapshot)
    workspace = Path(manifest["workspace_root"]) / f"GH-{issue}"
    state_path = state_dir / f"issue-{issue}.json"
    revision = issue_revision(issue)
    if state_path.exists():
        state = read(state_path)
        if state["issue_revision"] != revision:
            raise ValueError("Issue acceptance changed: inspect it and restart with a new state directory")
    else:
        state = {"issue_revision": revision, "snapshot_sha256": digest(snapshot / "manifest.json")}
        save(state_path, state)
    if state["snapshot_sha256"] != digest(snapshot / "manifest.json"):
        raise ValueError("Controller state belongs to another Symphony snapshot")
    record = gh(f"issues/{issue}")
    if record.get("state") == "open" and any(item["name"] == OPERATOR_LABEL for item in record.get("labels", [])):
        remove_readiness(issue, record, manifest["project"]["tracker"]["ready_label"], dry_run)
        return "waiting for essential operator input (needs-operator)"
    if state.get("merged"):
        if dry_run:
            return "already merged; dry run, no issue update"
        gh(f"issues/{issue}", "--method", "PATCH", "-f", "state=closed")
        return "already merged"
    # Recover a successful push if the process died before recording/closing it.
    if state.get("verified_head") == gh("git/ref/heads/main")["object"]["sha"]:
        if gh(f"git/commits/{state['verified_head']}")["tree"]["sha"] != state["tree"]:
            raise ValueError("Recovery tree does not match local verification")
        if dry_run:
            return "verified integration can be recovered; dry run, no state or issue update"
        state["merged"] = True
        save(state_path, state)
        gh(f"issues/{issue}", "--method", "PATCH", "-f", "state=closed")
        return "recovered verified integration"
    prs = gh(f"pulls?state=open&head=pabloxrl:agent/gh-{issue}&base=main")
    if not prs:
        return "waiting for PR"
    if len(prs) != 1:
        raise ValueError("Expected exactly one PR")
    pr = gh(f"pulls/{prs[0]['number']}")
    validate_pr(pr, issue)
    head, base = pr["head"]["sha"], gh("git/ref/heads/main")["object"]["sha"]
    expected = evidence_for(workspace, head, base, contract)
    if dry_run:
        return f"eligible PR #{pr['number']} at {head}; dry run, no validation or push"
    # A separate clone prevents the worker or another checkout changing files under a test.
    with tempfile.TemporaryDirectory(prefix=f"check-{issue}-", dir=state_dir) as temporary:
        checkout = Path(temporary) / "repository"
        run("git", "clone", "--no-hardlinks", "--no-checkout", str(workspace), str(checkout))
        run("git", "checkout", "--detach", head, cwd=checkout)
        run("git", "merge-base", "--is-ancestor", base, head, cwd=checkout)
        identities = run("git", "log", "--format=%an <%ae>%n%cn <%ce>", f"{base}..{head}", cwd=checkout).splitlines()
        if not identities or any(identity != IDENTITY for identity in identities):
            raise ValueError("Candidate commits must be authored and committed as pabloxrl")
        if issue == 37:
            # Run the controller's copy before candidate code, independently of verify.
            policy = Path(__file__).resolve().parents[1] / "proof_team"
            for name in ("Challenge.lean", "check.py"):
                if (checkout / "scripts/proof_team" / name).read_bytes() != (policy / name).read_bytes():
                    raise RepairNeeded(f"Restore independently reviewed proof policy {name}")
            if not (checkout / "proofs/TokenIdentityBridge.lean").is_file():
                raise RepairNeeded("Missing token identity refinement")
            gate = subprocess.run([sys.executable, "-I", str(policy / "check.py"),
                                   str(checkout / "proofs/TokenIdentity.lean")])
            if gate.returncode:
                raise RepairNeeded("Token identity comparison failed against controller policy")
        cache = workspace / ".tools" if reuse_tool_cache else tool_cache
        if cache is not None:
            metadata = copy_tool_cache(cache, checkout)
            save(state_dir / f"issue-{issue}-{head}-tools.json", metadata)
        log = state_dir / f"issue-{issue}-{head}.log"
        with log.open("w") as output:
            result = subprocess.run(["./scripts/verify"], cwd=checkout, stdout=output, stderr=subprocess.STDOUT, env=validation_environment())
        if result.returncode:
            raise RepairNeeded(f"Local verification failed; see {log}")
        if run("git", "status", "--porcelain", cwd=checkout):
            raise ValueError("Verification changed the candidate checkout")
        # Recheck source, acceptance, review, policy and remote refs after potentially long tests.
        if snapshot_contract(snapshot)[1] != contract or issue_revision(issue) != revision:
            raise ValueError("Policy or acceptance changed during local verification")
        if evidence_for(workspace, head, base, contract) != expected:
            raise ValueError("Evidence changed during local verification")
        latest = gh(f"pulls/{pr['number']}")
        validate_pr(latest, issue)
        if latest["head"]["sha"] != head or gh("git/ref/heads/main")["object"]["sha"] != base:
            raise RepairNeeded("Remote head or base changed; new verification is required")
        tree = run("git", "rev-parse", f"{head}^{{tree}}", cwd=checkout)
        # Keep immutable copies after Symphony archives or cleans its workspace.
        retained = state_dir / f"evidence-{issue}-{head}"
        retained.mkdir(exist_ok=True)
        for name in ("verification.json", "review.json", "acceptance.md"):
            (retained / name).write_bytes((workspace / ".nv-evidence" / name).read_bytes())
        save(retained / "manifest.json", manifest)
        state.update({"verified_head": head, "verified_base": base, "tree": tree, "log": str(log), "pr": pr["number"]})
        save(state_path, state)
        # Ancestor check above ensures this is a fast-forward. Lease is an atomic old-base guard.
        # Server branch protections still apply; never use an admin override.
        push_fast_forward(checkout, f"https://github.com/{REPO}.git", base, head)
        if gh("git/ref/heads/main")["object"]["sha"] != head:
            raise ValueError("Main moved after push; inspect the saved delivery before proceeding")
        if gh(f"git/commits/{head}")["tree"]["sha"] != tree:
            raise ValueError("Remote tree does not match the tested tree")
        state["merged"] = True
        save(state_path, state)
        # GitHub detects PRs integrated by ancestry; issue close is idempotent.
        gh(f"issues/{issue}", "--method", "PATCH", "-f", "state=closed")
        return f"merged PR #{pr['number']} at {head} after local checks"


def queue_repair(issue, snapshot, state_dir, reason, dry_run):
    manifest, contract = snapshot_contract(snapshot)
    state_path = state_dir / f"issue-{issue}.json"
    state = read(state_path)
    if state.get("merged") or state["issue_revision"] != issue_revision(issue):
        raise ValueError("Acceptance changed or integration completed; refusing repair dispatch")
    if state["snapshot_sha256"] != digest(snapshot / "manifest.json"):
        raise ValueError("Policy changed; refusing repair dispatch")
    record = gh(f"issues/{issue}")
    if record["state"] != "open":
        return "issue closed; no repair dispatched"
    if any(item["name"] == OPERATOR_LABEL for item in record["labels"]):
        remove_readiness(issue, record, manifest["project"]["tracker"]["ready_label"], dry_run)
        return "waiting for essential operator input (needs-operator)"
    prs = gh(f"pulls?state=open&head=pabloxrl:agent/gh-{issue}&base=main")
    if len(prs) != 1:
        return "PR no longer eligible; no repair dispatched"
    pr = gh(f"pulls/{prs[0]['number']}")
    validate_pr(pr, issue)
    head, base = pr["head"]["sha"], gh("git/ref/heads/main")["object"]["sha"]
    if head == base:
        return "candidate already integrated; no repair dispatched"
    evidence = Path(manifest["workspace_root"]) / f"GH-{issue}" / ".nv-evidence"
    acceptance = digest(evidence / "acceptance.md")
    for name in ("verification.json", "review.json"):
        value = read(evidence / name)
        if value.get("contract_sha256") != contract or value.get("acceptance_sha256") != acceptance:
            raise ValueError("Evidence policy or acceptance changed; refusing repair dispatch")
    label = manifest["project"]["tracker"]["ready_label"]
    if any(item["name"] == label for item in record["labels"]):
        return "worker already queued; waiting for fresh evidence"
    if dry_run:
        return f"repair needed: {reason}; dry run, no dispatch"
    fingerprint = hashlib.sha256(json.dumps([head, base, reason]).encode()).hexdigest()
    feedback = {"fingerprint": fingerprint, "head": head, "base": base, "reason": reason,
                "next_step": "Fetch and integrate current main, investigate this failure, then commit, verify, independently review, push, and deliver again. Do not weaken checks."}
    save(evidence / "integration-feedback.json", feedback)
    gh(f"issues/{issue}/labels", "--method", "POST", "-f", f"labels[]={label}")
    state["last_repair"] = feedback
    save(state_path, state)
    return f"queued worker repair for {head}: {reason}"


def poll(issue, snapshot, state_dir, dry_run, tool_cache=None, reuse_tool_cache=False):
    try:
        return _poll(issue, snapshot, state_dir, dry_run, tool_cache, reuse_tool_cache)
    except RepairNeeded as error:
        return queue_repair(issue, snapshot, state_dir, str(error), dry_run)


def validate_queue(value):
    if not isinstance(value, dict) or set(value) != {"version", "issues"} or type(value["version"]) is not int or value["version"] != 1:
        raise ValueError("Queue must have version 1 and an issues map")
    issues = value["issues"]
    if not isinstance(issues, dict) or not issues:
        raise ValueError("Queue must contain at least one issue")
    for issue, dependencies in issues.items():
        if not isinstance(issue, str) or not re.fullmatch(r"[1-9][0-9]*", issue):
            raise ValueError("Queue issue keys must be positive integers")
        if not isinstance(dependencies, list) or any(type(d) is not int or d < 1 for d in dependencies) or len(dependencies) != len(set(dependencies)):
            raise ValueError("Queue dependencies must be unique positive integers")
        if any(str(d) not in issues for d in dependencies):
            raise ValueError("Every dependency must be in the queue")
    visited, visiting = set(), set()
    def visit(issue):
        if issue in visiting:
            raise ValueError("Queue contains a dependency cycle")
        if issue not in visited:
            visiting.add(issue)
            for dependency in issues[issue]:
                visit(str(dependency))
            visiting.remove(issue)
            visited.add(issue)
    for issue in issues:
        visit(issue)
    return value


def load_queue(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("Duplicate queue key")
            result[key] = value
        return result
    digest(path)
    return validate_queue(json.loads(path.read_text(), object_pairs_hook=unique))


def queue_state(queue, state_dir):
    path = state_dir / "queue.json"
    if path.exists():
        state = read(path)
        if state["queue"] != queue:
            raise ValueError("Queue changed; start a new authorized run")
        return state
    state = {"queue": queue, "revisions": {i: issue_revision(int(i)) for i in queue["issues"]}, "released": []}
    save(path, state)
    return state


def verified_completion(issue, state_dir):
    """A closed issue alone is never a prerequisite receipt."""
    paths = sorted(state_dir.parent.glob(f"*/issue-{issue}.json"))
    if not any(read(path).get("merged") is True for path in paths):
        return False
    record = gh(f"issues/{issue}")
    if record["state"] != "closed":
        return False
    revision = issue_revision(issue)
    for path in paths:
        state = read(path)
        if state.get("merged") is not True or state.get("issue_revision") != revision:
            continue
        head, base = state.get("verified_head"), state.get("verified_base")
        if not all(isinstance(sha, str) and re.fullmatch(r"[0-9a-f]{40}", sha) for sha in (head, base)):
            continue
        evidence = path.parent / f"evidence-{issue}-{head}"
        try:
            manifest = read(evidence / "manifest.json")
            project = manifest["project"]
            if project["tracker"]["project"] != REPO or project["tracker"]["kind"] != "github" or project["base_branch"] != "main" or project["verify_commands"] != ["./scripts/verify"]:
                continue
            verification, review = read(evidence / "verification.json"), read(evidence / "review.json")
            expected = {"head": head, "base": base, "contract_sha256": verification["contract_sha256"],
                        "acceptance_sha256": digest(evidence / "acceptance.md")}
            validate_evidence(verification, review, expected)
        except (ValueError, KeyError, OSError):
            continue
        pr = gh(f"pulls/{state['pr']}")
        if (pr.get("merged") is not True or pr["base"]["ref"] != "main" or pr["base"]["repo"]["full_name"] != REPO
                or not pr["head"]["repo"] or pr["head"]["repo"]["full_name"] != REPO
                or pr["head"]["ref"] != f"agent/gh-{issue}" or pr["head"]["sha"] != head):
            continue
        if gh(f"git/commits/{head}")["tree"]["sha"] != state.get("tree"):
            continue
        main = gh("git/ref/heads/main")["object"]["sha"]
        if gh(f"compare/{head}...{main}")["status"] in {"ahead", "identical"}:
            return True
    return False


def remove_readiness(issue, record, label, dry_run):
    if not dry_run and any(item["name"] == label for item in record["labels"]):
        gh(f"issues/{issue}/labels/{label}", "--method", "DELETE")


def pause_queue(queue, label):
    """Run before starting Symphony so stale readiness cannot bypass dependencies."""
    for issue in queue["issues"]:
        record = gh(f"issues/{issue}")
        if record["state"] == "open":
            remove_readiness(issue, record, label, False)


def queue_gate(issue, queue, state_dir, label, dry_run=False, cache=None, workspace_root=None):
    cache = {} if cache is None else cache
    def cached(kind, number, get):
        key = (kind, number)
        if key not in cache:
            cache[key] = get()
        return cache[key]
    def revision(number):
        return cached("revision", number, lambda: issue_revision(number))
    def complete(number):
        return cached("complete", number, lambda: verified_completion(number, state_dir))
    state = queue_state(queue, state_dir)
    record = gh(f"issues/{issue}")
    if revision(issue) != state["revisions"][str(issue)]:
        remove_readiness(issue, record, label, dry_run)
        raise ValueError("Queue acceptance changed; inspect it and start a new authorized run")
    if record["state"] == "closed" and complete(issue):
        return False, "completed with verified integration receipt"
    if record["state"] != "open":
        return False, "issue closed without a current verified receipt; successors remain blocked"
    if any(item["name"] == OPERATOR_LABEL for item in record["labels"]):
        remove_readiness(issue, record, label, dry_run)
        return False, "waiting for essential operator input (needs-operator)"
    predecessors = set()
    def ancestors(number):
        for dependency in queue["issues"][str(number)]:
            if dependency not in predecessors:
                predecessors.add(dependency)
                ancestors(dependency)
    ancestors(issue)
    pending = [dependency for dependency in sorted(predecessors)
               if not complete(dependency)
               or revision(dependency) != state["revisions"][str(dependency)]]
    if pending:
        remove_readiness(issue, record, label, dry_run)
        return False, f"waiting for verified predecessors: {pending}"
    if issue not in state["released"]:
        prs = gh(f"pulls?state=open&head=pabloxrl:agent/gh-{issue}&base=main")
        ready = any(item["name"] == label for item in record["labels"])
        if dry_run:
            return False, "dependencies satisfied; dry run, no release"
        # A delivered PR is handled by verification/repair, not a second initial dispatch.
        if not ready and not any(not pr["draft"] for pr in prs):
            gh(f"issues/{issue}/labels", "--method", "POST", "-f", f"labels[]={label}")
        state["released"].append(issue)
        save(state_dir / "queue.json", state)
    elif not any(item["name"] == label for item in record["labels"]):
        prs = gh(f"pulls?state=open&head=pabloxrl:agent/gh-{issue}&base=main")
        if not prs:
            if dry_run:
                return False, "undelivered task needs continuation; dry run, no dispatch"
            # Missing implementation or failed checks remain agent work. Only an
            # explicit needs-operator label pauses this path for essential input.
            if issue_revision(issue) != state["revisions"][str(issue)]:
                raise ValueError("Queue acceptance changed before continuation")
            feedback = {"issue": issue, "issue_revision": state["revisions"][str(issue)],
                        "reason": "Released task is open with no readiness label and no open PR",
                        "next_step": "Resume existing work. Implement missing code or proofs and repair failed checks; these are not operator-input blockers. Fetch current main, preserve changes, finish acceptance, then verify, independently review and deliver. Use needs-operator only for essential unavailable authentication, permission or requirements.",
                        "time": time.time()}
            if workspace_root is not None:
                workspace = Path(workspace_root) / f"GH-{issue}"
                if (workspace / ".git").exists():
                    evidence = workspace / ".nv-evidence"
                    target = evidence / "integration-feedback.json"
                    if evidence.is_symlink() or target.is_symlink():
                        raise ValueError("Refusing symlinked continuation feedback")
                    save(target, feedback)
            gh(f"issues/{issue}/labels", "--method", "POST", "-f", f"labels[]={label}")
            state.setdefault("continuations", {})[str(issue)] = feedback
            save(state_dir / "queue.json", state)
            return True, "requeued unfinished work; missing implementation and failed checks remain actionable"
    return True, "released"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", type=Path, required=True)
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--issue", type=int, action="append", help="Explicitly authorized issue (repeatable)")
    selection.add_argument("--queue", type=Path, help="Authorized dependency queue JSON")
    parser.add_argument("--state-dir", type=Path, default=Path(".runtime/integration"))
    parser.add_argument("--once", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--interval", type=int, help="Poll seconds (queue: 60, explicit issues: 30)")
    cache = parser.add_mutually_exclusive_group()
    cache.add_argument("--tool-cache", type=Path, help="Snapshot installed tools from this trusted .tools directory")
    cache.add_argument("--reuse-tool-cache", action="store_true", help="Snapshot installed tools from each worker's .tools directory")
    args = parser.parse_args()
    queue = load_queue(args.queue) if args.queue else None
    if queue:
        args.issue = [int(i) for i in queue["issues"]]
    if args.interval is None:
        args.interval = 60 if queue else 30
    if min(args.issue) < 1 or args.interval < 1:
        parser.error("Issue numbers and interval must be positive")
    args.state_dir = args.state_dir.resolve()
    args.state_dir.mkdir(parents=True, exist_ok=True)
    with (args.state_dir / "controller.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        manifest = snapshot_contract(args.snapshot.resolve())[0] if queue else None
        label = manifest["project"]["tracker"]["ready_label"] if queue else None
        if queue:
            queue_state(queue, args.state_dir)
        while True:
            failed = False
            gate_cache = {}
            for issue in args.issue:
                try:
                    eligible, message = queue_gate(issue, queue, args.state_dir, label, args.dry_run, gate_cache, manifest["workspace_root"]) if queue else (True, "")
                    if eligible:
                        message = poll(issue, args.snapshot.resolve(), args.state_dir, args.dry_run, args.tool_cache, args.reuse_tool_cache)
                        gate_cache.clear()
                except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
                    message, failed = str(error), True
                record = {"time": time.time(), "issue": issue, "message": message}
                with (args.state_dir / "events.jsonl").open("a") as events:
                    events.write(json.dumps(record) + "\n")
                print(json.dumps(record), flush=True)
            if args.once or args.dry_run:
                return int(failed)
            time.sleep(args.interval)


if __name__ == "__main__":
    raise SystemExit(main())
