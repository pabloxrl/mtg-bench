# Ship when the local checks pass

`nv-symphony` develops issue branches, runs the project checks, and asks a fresh agent to review each candidate. This repository adds a small GitHub integration controller because nv-symphony's built-in integration currently supports GitLab only.

The controller waits for a non-draft PR from `agent/gh-<issue>` in this repository. Only issue numbers explicitly passed at startup are eligible. It checks Symphony's verification and review evidence, then reruns `./scripts/verify` in a separate clone. A passing candidate advances `main` automatically. There is no CI wait and no admin override of server rules.

## Start a development session

Install and authenticate the Codex and GitHub CLIs, install the pinned engine in your nv-symphony checkout, and add `nv-symphony-ready` to the authorized issue. From the repository:

```sh
./scripts/symphony/run.sh --nv-symphony ../nv-symphony --issue 1 --reuse-tool-cache
```

Repeat `--issue` for additional authorized issues. The launcher obtains the GitHub token from `gh auth token` without printing or storing it, starts Symphony, and starts integration against that run's exact snapshot. It supervises both processes; Ctrl-C stops both. Do not start a second controller while a session is already running.

The dashboard address is printed by Symphony. Controller events, verification logs, retained evidence, and integration results live in ignored `.runtime/`. The public repository contains no tokens or machine-specific paths.

If Symphony is already running, use the snapshot directory printed beside `Logs:`:

```sh
python3 scripts/symphony/integrate.py \
  --snapshot /path/to/nv-symphony/.runtime/projects/mtg-bench/runs/<run> \
  --issue 1 --state-dir .runtime/integration/<run> --reuse-tool-cache
```

Add `--dry-run` to inspect eligibility once without executing checks or pushing; add `--once` to attempt one complete integration pass. Dry-run still records the authorized acceptance snapshot locally.

## What the gate checks

- Same repository, exact issue branch, `main` target, non-draft PR.
- Clean worker checkout, matching PR head, current base, unchanged acceptance file, matching Symphony contract, and intact run snapshot checksums.
- Successful verification and a completed independent review with no blocking findings. Malformed or stale evidence is a failure.
- Every candidate commit uses `pabloxrl` as author and committer.
- Local checks pass in an isolated clone and leave it clean. Head, base, evidence, issue acceptance, and policy are checked again afterward.
- A fast-forward ancestry check and an explicit expected-old-SHA push lease. If `main` moves concurrently, the server rejects the push. The controller never rewinds history.
- The remote commit and tree match the tested candidate before closing the issue. GitHub recognizes an integrated PR through commit ancestry.

The first poll records the issue title, body, and comments as the authorized acceptance revision. Keep one mutable status comment prefixed **exactly** with `<!-- nv-symphony-workpad -->`; that comment alone is excluded. Additional comments or acceptance edits block integration. Review such changes, let the worker refresh its evidence, and start with a new state directory to authorize the revised acceptance. The controller does not silently reinterpret new instructions.

The lease guards the destination branch atomically. GitHub does not offer a single atomic transaction guarding both a source PR branch and a direct destination push: the PR head is rechecked immediately before the push, and only the tested commit is pushed. A concurrently advanced PR branch may remain open even though its tested ancestor landed. Inspect that case before continuing.

Evidence and snapshots are local audit records, not tamper-proof attestations against a hostile process running as the same OS user. This workflow is for trusted project agents. Verification scripts execute project code, as they do during normal local development.

## Test the controller

```sh
python3 -m unittest discover -s tests -p test_integration.py -v
```

Tests cover failed and stale evidence, malformed or blocking review, changed acceptance, dirty workspaces, branch scope, and real Git repositories exercising successful fast-forward integration, a stale lease, and rejection of backwards history.

## Installed proof tools

Full validation needs the pinned Aeneas/Charon toolchain described in `proofs/README.md`. `--reuse-tool-cache` copies installed tools from each worker into the isolated check clone. Alternatively, pass `--tool-cache /path/to/.tools` to use an operator-provisioned cache. These are trusted installed tools, not downloaded automatically by the integration controller.

The controller copies only Aeneas/Charon and checksum-checked Bazel executables; it excludes Bazel build outputs. On macOS, copy-on-write snapshots avoid duplicating toolchain storage. Copies are independent of later worker edits, and escaping symlinks are rejected. The ordinary verification script still checks pinned extractor revisions, regenerated output hashes and the proofs. A new worker must install the extraction prerequisites before delivery. No cache option skips any verification step.

## Automatic repair

When the base or candidate moves, evidence becomes stale, or isolated local verification fails, the controller returns an eligible open issue to `nv-symphony-ready`. The reason and next steps are saved in the worker’s `.nv-evidence/integration-feedback.json` and the controller state. Workers should read that feedback when resuming, integrate current `main`, fix the failure, and repeat verification and independent review. Requeue uses only the readiness label; it does not add comments or alter acceptance. A worker already queued is left alone.

Repair does not authorize a merge. Policy or acceptance changes, draft or unrelated PRs, and completed integrations are never automatically requeued. Changed acceptance still requires inspection and a fresh authorized state directory as described above. Dry runs never dispatch repair, close an issue, or record a recovered merge; they may only create the documented initial acceptance snapshot and local event log.

Validation subprocesses receive only an allowlist of platform and tool-path environment variables. Controller authentication and unrelated host credentials are not inherited by build commands or their logs. GitHub API calls and pushes keep the controller's authenticated environment.
