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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", type=Path, required=True)
    parser.add_argument("--issue", type=int, action="append", required=True, help="Explicitly authorized issue (repeatable)")
    parser.add_argument("--state-dir", type=Path, default=Path(".runtime/integration"))
    parser.add_argument("--once", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--interval", type=int, default=30)
    cache = parser.add_mutually_exclusive_group()
    cache.add_argument("--tool-cache", type=Path, help="Snapshot installed tools from this trusted .tools directory")
    cache.add_argument("--reuse-tool-cache", action="store_true", help="Snapshot installed tools from each worker's .tools directory")
    args = parser.parse_args()
    if min(args.issue) < 1 or args.interval < 1:
        parser.error("Issue numbers and interval must be positive")
    args.state_dir = args.state_dir.resolve()
    args.state_dir.mkdir(parents=True, exist_ok=True)
    with (args.state_dir / "controller.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        while True:
            failed = False
            for issue in args.issue:
                try:
                    message = poll(issue, args.snapshot.resolve(), args.state_dir, args.dry_run, args.tool_cache, args.reuse_tool_cache)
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
