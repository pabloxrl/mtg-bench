"""Fail-closed tests for the locally gated integration controller."""
import copy
import importlib.util
from pathlib import Path
import tempfile
import subprocess
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("integration", Path(__file__).parents[1] / "scripts/symphony/integrate.py")
integration = importlib.util.module_from_spec(spec)
spec.loader.exec_module(integration)


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        self.expected = {"head": "candidate", "base": "main", "contract_sha256": "contract", "acceptance_sha256": "acceptance"}
        self.verification = {**self.expected, "passed": True, "commands": [{"command": "./scripts/verify", "exit_code": 0, "log": "verify.log"}]}
        self.review = {**self.expected, "passed": True, "verdict": "pass", "status": "complete", "findings": []}

    def validate(self):
        integration.validate_evidence(self.verification, self.review, self.expected)

    def test_pass(self):
        self.validate()

    def test_each_stale_binding_fails(self):
        for evidence in (self.verification, self.review):
            for field in self.expected:
                with self.subTest(field=field):
                    old = evidence[field]
                    evidence[field] = "changed"
                    with self.assertRaises(ValueError):
                        self.validate()
                    evidence[field] = old

    def test_failed_or_nonboolean_pass_fails(self):
        for value in (False, None, 1, "true"):
            self.review["passed"] = value
            with self.assertRaises(ValueError):
                self.validate()

    def test_blocking_review_fails(self):
        self.review["findings"] = [{"severity": "blocking", "description": "Incorrect rules", "evidence": "engine.rs"}]
        with self.assertRaises(ValueError):
            self.validate()

    def test_malformed_review_fails(self):
        for findings in (None, {}, ["pass"], [{"severity": "advisory"}], [{"severity": "unknown", "evidence": "", "description": ""}]):
            self.review["findings"] = findings
            with self.assertRaises(ValueError):
                self.validate()

    def test_missing_failed_or_wrong_command_fails(self):
        for commands in ([], None, [None], [{"command": "true", "exit_code": 0}], [{"command": "./scripts/verify", "exit_code": 1}], [{"command": "./scripts/verify", "exit_code": False}]):
            self.verification["commands"] = commands
            with self.assertRaises(ValueError):
                self.validate()

    def test_dirty_worker_fails_before_reading_evidence(self):
        with patch.object(integration, "run", return_value=" M src/lib.rs"):
            with self.assertRaisesRegex(ValueError, "dirty"):
                integration.evidence_for(Path("unused"), "candidate", "base", "contract")

    def test_worker_revision_mismatch(self):
        with patch.object(integration, "run", side_effect=["", "other"]):
            with self.assertRaisesRegex(ValueError, "match"):
                integration.evidence_for(Path("unused"), "candidate", "base", "contract")


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.pr = {"state": "open", "draft": False, "base": {"ref": "main", "repo": {"full_name": integration.REPO}},
                   "head": {"ref": "agent/gh-1", "repo": {"full_name": integration.REPO}}}

    def test_same_repo_allowed_branch(self):
        integration.validate_pr(self.pr, 1)

    def test_fork_wrong_branch_draft_and_closed_fail(self):
        for mutate in (lambda p: p.update(draft=True), lambda p: p.update(state="closed"),
                       lambda p: p["head"].update(ref="other"), lambda p: p["head"].update(repo=None),
                       lambda p: p["head"]["repo"].update(full_name="stranger/mtg-bench"),
                       lambda p: p["base"].update(ref="other")):
            pr = copy.deepcopy(self.pr)
            mutate(pr)
            with self.assertRaises(ValueError):
                integration.validate_pr(pr, 1)

    def test_changed_remote_acceptance_blocks_before_pr_lookup(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            snapshot = root / "snapshot"
            snapshot.mkdir()
            (snapshot / "manifest.json").write_text("{}")
            integration.save(root / "issue-1.json", {"issue_revision": "old", "snapshot_sha256": integration.digest(snapshot / "manifest.json")})
            with patch.object(integration, "snapshot_contract", return_value=({"workspace_root": str(root)}, "contract")), patch.object(integration, "issue_revision", return_value="new"), patch.object(integration, "gh") as api:
                with self.assertRaisesRegex(ValueError, "acceptance changed"):
                    integration.poll(1, snapshot, root, False)
                api.assert_not_called()

    def test_symlink_evidence_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "real").write_text("{}")
            (root / "link").symlink_to(root / "real")
            with self.assertRaises(ValueError):
                integration.read(root / "link")


class RecoveryAndRepairTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.snapshot = self.root / "snapshot"
        self.snapshot.mkdir()
        (self.snapshot / "manifest.json").write_text("{}")
        self.state = {"issue_revision": "same", "snapshot_sha256": integration.digest(self.snapshot / "manifest.json")}
        integration.save(self.root / "issue-1.json", self.state)
        self.manifest = {"workspace_root": str(self.root), "project": {"tracker": {"ready_label": "nv-symphony-ready"}}}
        self.pr = {"number": 2, "state": "open", "draft": False,
                   "base": {"ref": "main", "repo": {"full_name": integration.REPO}},
                   "head": {"sha": "candidate", "ref": "agent/gh-1", "repo": {"full_name": integration.REPO}}}
        self.record = {"state": "open", "labels": []}
        self.comments = []
        evidence = self.root / "GH-1/.nv-evidence"
        evidence.mkdir(parents=True)
        (evidence / "acceptance.md").write_text("Acceptance")
        for name in ("verification.json", "review.json"):
            integration.save(evidence / name, {"contract_sha256": "contract", "acceptance_sha256": integration.digest(evidence / "acceptance.md")})
        self.patches = [patch.object(integration, "snapshot_contract", return_value=(self.manifest, "contract")),
                        patch.object(integration, "issue_revision", return_value="same"),
                        patch.object(integration, "gh", side_effect=self.api),
                        patch.object(integration, "run", side_effect=lambda *a, **k: __import__('json').dumps([self.comments]))]
        self.mocks = [p.start() for p in self.patches]
        for p in self.patches:
            self.addCleanup(p.stop)

    def api(self, endpoint, *args):
        if endpoint == "issues/1" and not args:
            return self.record
        if endpoint.startswith("pulls?"):
            return [self.pr]
        if endpoint == "pulls/2":
            return self.pr
        if endpoint == "git/ref/heads/main":
            return {"object": {"sha": "main"}}
        if endpoint == "git/commits/main":
            return {"tree": {"sha": "tree"}}
        return {}

    def mutations(self):
        return [c for c in self.mocks[2].call_args_list if "--method" in c.args]

    def test_dry_run_never_closes_merged_issue(self):
        self.state["merged"] = True
        integration.save(self.root / "issue-1.json", self.state)
        integration.poll(1, self.snapshot, self.root, True)
        self.assertEqual(self.mutations(), [])

    def test_dry_run_recovery_does_not_save_or_close(self):
        self.state.update(verified_head="main", tree="tree")
        integration.save(self.root / "issue-1.json", self.state)
        integration.poll(1, self.snapshot, self.root, True)
        self.assertEqual(integration.read(self.root / "issue-1.json"), self.state)
        self.assertEqual(self.mutations(), [])

    def test_stale_evidence_requeues_without_comment_spam(self):
        with patch.object(integration, "_poll", side_effect=integration.RepairNeeded("stale base")):
            result = integration.poll(1, self.snapshot, self.root, False)
        self.assertIn("queued worker repair", result)
        calls = self.mutations()
        self.assertEqual([c.args[0] for c in calls], ["issues/1/labels"])
        feedback = integration.read(self.root / "GH-1/.nv-evidence/integration-feedback.json")
        self.assertEqual(feedback["reason"], "stale base")
        self.assertEqual(feedback["head"], "candidate")

    def test_dry_run_repair_makes_no_remote_mutations(self):
        integration.queue_repair(1, self.snapshot, self.root, "local verification failed", True)
        self.assertEqual(self.mutations(), [])
        self.assertEqual(integration.read(self.root / "issue-1.json"), self.state)

    def test_running_worker_does_not_get_duplicate_repair(self):
        self.record["labels"] = [{"name": "nv-symphony-ready"}]
        integration.queue_repair(1, self.snapshot, self.root, "stale base", False)
        self.assertEqual(self.mutations(), [])

    def test_changed_acceptance_policy_and_draft_do_not_requeue(self):
        self.mocks[1].return_value = "changed"
        with self.assertRaisesRegex(ValueError, "Acceptance changed"):
            integration.queue_repair(1, self.snapshot, self.root, "stale base", False)
        self.mocks[1].return_value = "same"
        evidence = self.root / "GH-1/.nv-evidence/verification.json"
        original = integration.read(evidence)
        integration.save(evidence, {**original, "contract_sha256": "changed"})
        with self.assertRaisesRegex(ValueError, "policy or acceptance changed"):
            integration.queue_repair(1, self.snapshot, self.root, "stale base", False)
        integration.save(evidence, original)
        self.pr["draft"] = True
        with self.assertRaises(ValueError):
            integration.queue_repair(1, self.snapshot, self.root, "stale base", False)
        self.assertEqual(self.mutations(), [])

    def test_operator_label_blocks_stale_delivery_repair(self):
        self.record["labels"] = [{"name": "needs-operator"}]
        result = integration.queue_repair(1, self.snapshot, self.root, "stale base", False)
        self.assertIn("essential operator input", result)
        self.assertEqual(self.mutations(), [])

    def test_local_failure_is_routed_to_repair(self):
        with patch.object(integration, "_poll", side_effect=integration.RepairNeeded("Local verification failed")):
            self.assertIn("queued worker repair", integration.poll(1, self.snapshot, self.root, False))
        self.assertEqual([c.args[0] for c in self.mutations()], ["issues/1/labels"])


class ValidationEnvironmentTests(unittest.TestCase):
    def test_only_tool_and_platform_locations_reach_checks(self):
        env = {"HOME": "/home/test", "PATH": "/usr/bin", "RUSTUP_HOME": "/rust",
               "NV_SYMPHONY_GITHUB_TOKEN": "dummy", "EXAMPLE_API_KEY": "dummy",
               "AWS_SECRET_ACCESS_KEY": "dummy", "UNRELATED_SETTING": "dummy"}
        with patch.dict(integration.os.environ, env, clear=True):
            self.assertEqual(integration.validation_environment(),
                             {"HOME": "/home/test", "PATH": "/usr/bin", "RUSTUP_HOME": "/rust"})


class ToolCacheTests(unittest.TestCase):
    def test_bazel_copy_is_independent_and_skips_build_cache(self):
        import hashlib
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source, checkout = root / 'source', root / 'checkout'
            source.mkdir(); checkout.mkdir()
            binary = source / 'bazel-8.4.2-darwin-arm64'
            binary.write_bytes(b'installed binary')
            binary.chmod(0o755)
            binary.with_name(binary.name + '.sha256').write_text(hashlib.sha256(binary.read_bytes()).hexdigest())
            (source / 'bazel-root').mkdir()
            integration.copy_tool_cache(source, checkout)
            binary.write_bytes(b'changed source')
            self.assertEqual((checkout / '.tools' / binary.name).read_bytes(), b'installed binary')
            self.assertFalse((checkout / '.tools/bazel-root').exists())

    def test_bad_checksum_and_escaping_symlink_fail(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source, checkout = root / 'source', root / 'checkout'
            source.mkdir(); checkout.mkdir()
            binary = source / 'bazel-8.4.2-darwin-arm64'
            binary.write_bytes(b'bad')
            binary.with_name(binary.name + '.sha256').write_text('0' * 64)
            with self.assertRaisesRegex(ValueError, 'checksum mismatch'):
                integration.copy_tool_cache(source, checkout)
            tool = source / 'aeneas'; tool.mkdir()
            (tool / 'escape').symlink_to('/tmp')
            with self.assertRaisesRegex(ValueError, 'escapes'):
                integration.check_tool_tree(tool)


class QueueTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.state_dir = self.root / "run"
        self.state_dir.mkdir()
        self.queue = {"version": 1, "issues": {"3": [], "4": [3]}}
        self.records = {3: {"state": "open", "labels": []}, 4: {"state": "open", "labels": []}}
        self.api = patch.object(integration, "gh", side_effect=self.call).start()
        self.addCleanup(patch.stopall)
        self.revision = patch.object(integration, "issue_revision", side_effect=lambda i: f"revision-{i}").start()
        self.completed = patch.object(integration, "verified_completion", return_value=False).start()

    def call(self, endpoint, *args):
        if endpoint in {"issues/3", "issues/4"}:
            return self.records[int(endpoint[-1])]
        if endpoint in {"issues/3/labels", "issues/4/labels"} and "POST" in args:
            label = next(value.removeprefix("labels[]=") for value in args if value.startswith("labels[]="))
            record = self.records[int(endpoint.split("/")[1])]
            if not any(item["name"] == label for item in record["labels"]):
                record["labels"].append({"name": label})
            return record["labels"]
        if endpoint.startswith("pulls?"):
            return []
        return {}

    def mutations(self):
        return [c.args for c in self.api.call_args_list if "--method" in c.args]

    def test_graph_validation_rejects_bad_dependencies_duplicates_cycles(self):
        for issues in ({"0": []}, {"3": [True]}, {"3": [4]}, {"3": [3]}, {"3": [4, 4], "4": []}, {"3": [4], "4": [3]}):
            with self.subTest(issues=issues), self.assertRaises(ValueError):
                integration.validate_queue({"version": 1, "issues": issues})
        queue_file = self.root / "queue.json"
        queue_file.write_text('{"version":1,"issues":{"3":[],"3":[]}}')
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            integration.load_queue(queue_file)
        self.assertEqual(integration.validate_queue(self.queue), self.queue)

    def test_release_once_and_wait_for_verified_predecessor(self):
        eligible, _ = integration.queue_gate(3, self.queue, self.state_dir, "ready")
        self.assertTrue(eligible)
        integration.queue_gate(3, self.queue, self.state_dir, "ready")
        self.assertEqual([c[0] for c in self.mutations()], ["issues/3/labels"])
        self.assertFalse(integration.queue_gate(4, self.queue, self.state_dir, "ready")[0])
        self.completed.return_value = True
        self.assertTrue(integration.queue_gate(4, self.queue, self.state_dir, "ready")[0])
        self.assertEqual([c[0] for c in self.mutations()], ["issues/3/labels", "issues/4/labels"])

    def test_released_undelivered_task_resumes_with_local_feedback(self):
        integration.queue_gate(3, self.queue, self.state_dir, "ready")
        self.records[3]["labels"] = []  # worker stopped before creating a PR
        workspace = self.root / "GH-3"
        (workspace / ".git").mkdir(parents=True)
        result = integration.queue_gate(3, self.queue, self.state_dir, "ready", workspace_root=self.root)
        self.assertIn("requeued unfinished work", result[1])
        self.assertEqual([c[0] for c in self.mutations()], ["issues/3/labels", "issues/3/labels"])
        feedback = integration.read(workspace / ".nv-evidence/integration-feedback.json")
        self.assertIn("Implement missing code or proofs", feedback["next_step"])
        integration.queue_gate(3, self.queue, self.state_dir, "ready", workspace_root=self.root)
        self.assertEqual(len(self.mutations()), 2)

    def test_continuation_dry_run_and_existing_pr_never_requeue(self):
        integration.queue_gate(3, self.queue, self.state_dir, "ready")
        self.records[3]["labels"] = []
        before = integration.read(self.state_dir / "queue.json")
        result = integration.queue_gate(3, self.queue, self.state_dir, "ready", True)
        self.assertIn("dry run", result[1])
        self.assertEqual(integration.read(self.state_dir / "queue.json"), before)
        for draft in (False, True):
            self.api.side_effect = lambda endpoint, *a: [{"draft": draft}] if endpoint.startswith("pulls?") else self.call(endpoint, *a)
            integration.queue_gate(3, self.queue, self.state_dir, "ready")
        self.assertEqual(len(self.mutations()), 1)

    def test_operator_label_pauses_initial_and_continuation_dispatch(self):
        self.records[3]["labels"] = [{"name": "needs-operator"}]
        result = integration.queue_gate(3, self.queue, self.state_dir, "ready")
        self.assertIn("essential operator input", result[1])
        self.assertFalse(result[0])
        state = integration.read(self.state_dir / "queue.json")
        state["released"] = [3]; integration.save(self.state_dir / "queue.json", state)
        self.assertFalse(integration.queue_gate(3, self.queue, self.state_dir, "ready")[0])
        self.assertEqual(self.mutations(), [])

    def test_completed_and_blocked_released_tasks_do_not_continue(self):
        integration.queue_state(self.queue, self.state_dir)
        state = integration.read(self.state_dir / "queue.json")
        state["released"] = [3, 4]; integration.save(self.state_dir / "queue.json", state)
        self.assertFalse(integration.queue_gate(4, self.queue, self.state_dir, "ready")[0])
        self.records[3]["state"] = "closed"; self.completed.return_value = True
        self.assertFalse(integration.queue_gate(3, self.queue, self.state_dir, "ready")[0])
        self.assertEqual(self.mutations(), [])

    def test_closed_predecessor_without_receipt_does_not_unlock(self):
        self.records[3]["state"] = "closed"
        self.assertFalse(integration.queue_gate(4, self.queue, self.state_dir, "ready")[0])
        self.assertEqual(self.mutations(), [])

    def test_premature_ready_label_is_removed(self):
        self.records[4]["labels"] = [{"name": "ready"}]
        self.assertFalse(integration.queue_gate(4, self.queue, self.state_dir, "ready")[0])
        self.assertEqual(self.mutations(), [("issues/4/labels/ready", "--method", "DELETE")])

    def test_acceptance_change_stops_release(self):
        integration.queue_state(self.queue, self.state_dir)
        self.revision.side_effect = lambda i: "changed"
        with self.assertRaisesRegex(ValueError, "acceptance changed"):
            integration.queue_gate(3, self.queue, self.state_dir, "ready")
        self.assertEqual(self.mutations(), [])

    def test_changed_transitive_predecessor_blocks_release(self):
        self.queue["issues"]["5"] = [4]
        self.records[5] = {"state": "open", "labels": []}
        integration.queue_state(self.queue, self.state_dir)
        self.api.side_effect = lambda endpoint, *a: self.records[5] if endpoint == "issues/5" else self.call(endpoint, *a)
        self.completed.return_value = True
        self.revision.side_effect = lambda i: "changed" if i == 3 else f"revision-{i}"
        self.assertFalse(integration.queue_gate(5, self.queue, self.state_dir, "ready")[0])
        self.assertEqual(self.mutations(), [])

    def test_dry_run_never_releases(self):
        integration.queue_gate(3, self.queue, self.state_dir, "ready", True)
        self.assertEqual(self.mutations(), [])
        self.assertEqual(integration.read(self.state_dir / "queue.json")["released"], [])

    def test_delivered_pr_not_redispatched(self):
        self.api.side_effect = lambda endpoint, *a: [{"draft": False}] if endpoint.startswith("pulls?") else self.call(endpoint, *a)
        self.assertTrue(integration.queue_gate(3, self.queue, self.state_dir, "ready")[0])
        self.assertEqual(self.mutations(), [])


class CompletionReceiptTests(unittest.TestCase):
    def test_restart_requires_receipt_review_acceptance_merged_pr_and_ancestry(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            previous, current = root / "old-run", root / "new-run"
            previous.mkdir(); current.mkdir()
            head, base = "a" * 40, "b" * 40
            state = {"merged": True, "issue_revision": "accepted", "verified_head": head, "verified_base": base, "tree": "tree", "pr": 9}
            integration.save(previous / "issue-3.json", state)
            evidence = previous / f"evidence-3-{head}"
            evidence.mkdir()
            (evidence / "acceptance.md").write_text("criteria")
            binding = {"head": head, "base": base, "contract_sha256": "contract", "acceptance_sha256": integration.digest(evidence / "acceptance.md")}
            integration.save(evidence / "verification.json", {**binding, "passed": True, "commands": [{"command": "./scripts/verify", "exit_code": 0}]})
            review = {**binding, "passed": True, "status": "complete", "verdict": "pass", "findings": []}
            integration.save(evidence / "review.json", review)
            integration.save(evidence / "manifest.json", {"project": {"tracker": {"kind": "github", "project": integration.REPO}, "base_branch": "main", "verify_commands": ["./scripts/verify"]}})
            pr = {"merged": True, "base": {"ref": "main", "repo": {"full_name": integration.REPO}}, "head": {"ref": "agent/gh-3", "sha": head, "repo": {"full_name": integration.REPO}}}
            ancestry = {"status": "ahead"}
            def api(endpoint, *args):
                if endpoint == "issues/3": return {"state": "closed"}
                if endpoint == "pulls/9": return pr
                if endpoint.startswith("git/commits/"): return {"tree": {"sha": "tree"}}
                if endpoint == "git/ref/heads/main": return {"object": {"sha": "c" * 40}}
                if endpoint.startswith("compare/"): return ancestry
                raise AssertionError(endpoint)
            with patch.object(integration, "gh", side_effect=api), patch.object(integration, "issue_revision", return_value="accepted") as revision:
                self.assertTrue(integration.verified_completion(3, current))
                ancestry["status"] = "diverged"
                self.assertFalse(integration.verified_completion(3, current))
                ancestry["status"] = "ahead"
                revision.return_value = "changed"
                self.assertFalse(integration.verified_completion(3, current))
                revision.return_value = "accepted"
                integration.save(evidence / "review.json", {**review, "passed": False})
                self.assertFalse(integration.verified_completion(3, current))


class ProvisionTests(unittest.TestCase):
    def test_missing_source_and_independent_install_without_overwrite(self):
        import sys
        script = Path(__file__).parents[1] / "scripts/symphony/provision.py"
        with patch.dict(sys.modules, {"integrate": integration}):
            spec = importlib.util.spec_from_file_location("provision", script)
            provision = importlib.util.module_from_spec(spec); spec.loader.exec_module(provision)
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            checkout, source = root / "checkout", root / "source"
            checkout.mkdir()
            with self.assertRaisesRegex(ValueError, "missing"):
                provision.provision(checkout, source)
            source.mkdir(); (source / "aeneas").mkdir()
            required = ("src/_build/default/main.exe", "charon/charon/target/release/charon", "charon/charon/target/release/charon-driver")
            with self.assertRaisesRegex(ValueError, "incomplete"):
                provision.provision(checkout, source)
            for name in required:
                tool = source / "aeneas" / name
                tool.parent.mkdir(parents=True, exist_ok=True); tool.write_text("installed")
            def copy(src, dest):
                for name in required:
                    tool = dest / ".tools/aeneas" / name
                    tool.parent.mkdir(parents=True, exist_ok=True); tool.write_text("installed")
                (dest / ".tools/aeneas/tool").write_text("installed")
            with patch.object(provision, "copy_tool_cache", side_effect=copy) as copier:
                provision.provision(checkout, source)
                (checkout / ".tools/aeneas/tool").write_text("worker change")
                provision.provision(checkout, source)
                self.assertEqual(copier.call_count, 1)
                self.assertEqual((checkout / ".tools/aeneas/tool").read_text(), "worker change")


class PushTests(unittest.TestCase):
    def test_exact_base_fast_forward_and_stale_base_rejection(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            remote, checkout = root / "remote.git", root / "checkout"
            integration.run("git", "init", "--bare", str(remote))
            integration.run("git", "init", "-b", "main", str(checkout))
            integration.run("git", "config", "user.name", "pabloxrl", cwd=checkout)
            integration.run("git", "config", "user.email", "3399745+pabloxrl@users.noreply.github.com", cwd=checkout)
            def commit(text):
                (checkout / "file").write_text(text)
                integration.run("git", "add", "file", cwd=checkout)
                integration.run("git", "commit", "-m", text, cwd=checkout)
                return integration.run("git", "rev-parse", "HEAD", cwd=checkout)
            base = commit("base")
            integration.run("git", "push", str(remote), "HEAD:main", cwd=checkout)
            head = commit("candidate")
            integration.push_fast_forward(checkout, str(remote), base, head)
            self.assertEqual(integration.run("git", "rev-parse", "main", cwd=remote), head)
            next_head = commit("next")
            with self.assertRaises(subprocess.CalledProcessError):
                integration.push_fast_forward(checkout, str(remote), base, next_head)
            self.assertEqual(integration.run("git", "rev-parse", "main", cwd=remote), head)
            # Even with a correct lease, never permit a backwards move.
            with self.assertRaises(subprocess.CalledProcessError):
                integration.push_fast_forward(checkout, str(remote), head, base)
            self.assertEqual(integration.run("git", "rev-parse", "main", cwd=remote), head)


if __name__ == "__main__":
    unittest.main()
