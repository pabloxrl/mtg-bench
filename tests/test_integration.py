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
