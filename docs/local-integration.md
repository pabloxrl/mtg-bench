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

The controller snapshots Aeneas/Charon, checksum-checked Bazel executables and
verified Bazel repository downloads. It excludes Bazel build outputs. On macOS, copy-on-write snapshots avoid duplicating toolchain storage. Copies are independent of later worker edits, and escaping symlinks are rejected. The ordinary verification script still checks pinned extractor revisions, regenerated output hashes and the proofs. A new worker must install the extraction prerequisites before delivery. No cache option skips any verification step.

## Automatic repair

When the base or candidate moves, evidence becomes stale, or isolated local verification fails, the controller returns an eligible open issue to `nv-symphony-ready`. The reason and next steps are saved in the worker’s `.nv-evidence/integration-feedback.json` and the controller state. Workers should read that feedback when resuming, integrate current `main`, fix the failure, and repeat verification and independent review. Requeue uses only the readiness label; it does not add comments or alter acceptance. A worker already queued is left alone.

Repair does not authorize a merge. Policy or acceptance changes, draft or unrelated PRs, and completed integrations are never automatically requeued. Changed acceptance still requires inspection and a fresh authorized state directory as described above. Dry runs never dispatch repair, close an issue, or record a recovered merge; they may only create the documented initial acceptance snapshot and local event log.

Validation subprocesses receive only an allowlist of platform and tool-path environment variables. Controller authentication and unrelated host credentials are not inherited by build commands or their logs. GitHub API calls and pushes keep the controller's authenticated environment.

## Work through a dependent milestone

Use a versioned queue when later issues need earlier proof work:

```sh
./scripts/symphony/run.sh --nv-symphony ../nv-symphony \
  --queue symphony-queue.json --reuse-tool-cache
```

The queue is a small JSON dependency graph. Every referenced issue must appear
in the graph; repeated dependencies, invalid IDs, and cycles are rejected:

```json
{"version": 1, "issues": {"3": [], "4": [3], "5": [4]}}
```

Stop an existing paired service before starting a new one. Before starting
Symphony, the launcher removes readiness from open issues in this queue. The
integration controller snapshots the queue and each issue's acceptance revision,
then releases the first eligible issue. It releases each successor only after
all its direct and indirect predecessors have verified integration receipts.
Polling defaults to 60 seconds for queues, and 30 seconds for explicit `--issue`
runs. The two selection modes are mutually exclusive.

A receipt requires retained passing verification and independent review, a
matching closed issue and merged same-repository issue PR, and the tested commit
still being an ancestor of `main`. Manually closing an issue is insufficient.
Receipts from previous run directories under `.runtime/integration/` support
restart without repeating completed work; keep those directories and their
retained evidence. Missing evidence blocks release. Completed issues whose
acceptance changes no longer satisfy dependencies. Restart with a new authorized
run only after inspecting changed acceptance and refreshing the affected work.

Readiness is added once per initial dispatch. A delivered PR waits for its merge
checks; stale delivery repair remains the existing label-and-feedback mechanism.
A premature readiness label on a blocked queued issue is removed on the next
poll, and the integration gate remains closed. Do not manually label dependent
issues ready: Symphony can observe that label between controller polls. Startup
removal prevents old labels from bypassing the initial dependency check.

The launcher sets `MTG_BENCH_TOOL_CACHE` to `--tool-cache` when supplied, otherwise
to this repository's installed `.tools` directory. Project setup invokes
`scripts/symphony/provision.py` to snapshot those installed tools into new worker
checkouts. Existing installations are left unchanged; incomplete installations
fail with a repair message rather than being silently overwritten. No absolute
machine path is committed, and the environment variable contains a cache path,
not credentials. Installation remains governed by `proofs/README.md`.

## Continue unfinished work

A released queue task that is still open, has no readiness label, and has no
open PR is automatically returned to readiness while its acceptance is unchanged
and every prerequisite remains verified. Missing code, incomplete proofs, failed
checks, and ordinary implementation obstacles remain agent work. The controller
records continuation instructions in local integration state and, when the
worker checkout exists, `.nv-evidence/integration-feedback.json`. It does not
post comments or rewrite acceptance. Existing readiness and open PRs do not
cause repeated continuation dispatches; merge and review gates are unchanged.

Use the explicit `needs-operator` label only when essential authentication,
permission, or a required requirement/decision genuinely needs the user's input.
That label pauses release, continuation, stale-delivery repair, and integration.
Removing it allows the existing acceptance to continue. A failed implementation
or unproved theorem alone is not a reason to use it. Changed acceptance still
requires the documented reviewed restart instead of silently adopting new work.

## Optional reference engines in the full gate

`./scripts/verify` now ends with `./scripts/reference-validation --setup`.
The isolated clone provisions the pinned public XMage/Forge source gitlinks and
checksum-checked JDK/Maven locally. To warm the operator checkout, run
`./scripts/reference-setup --build` and `./scripts/bazel test //...` once there.
Pass that checkout's `.tools` with `--tool-cache`. New workers and isolated
validation clones receive copies of the archives, Git packs from the adjacent
`third_party` checkouts, and Maven downloads with remote provenance and
matching SHA-1 sidecars. The sidecars detect corruption. Only use a trusted
source. Locally installed artifacts, failed download markers, Git configuration
and compiled engine classes stay behind. The controller records file counts
in its tools receipt. A cache miss can still require network access. Rewarm
the trusted checkout after pin changes. Workers cannot publish to it via setup.

Maven runs offline first and retries online on resolution misses. Git and
Maven retry transient transport failures. Each checkout still verifies Git
revisions, applies the pinned patches and runs the live comparisons. Normal Rust play still
needs neither source checkout nor Java. No controller policy or acceptance gate
is bypassed. See [the comparison contract](../references/README.md): the live gate
reproduces explicit terminal-state discrepancies without labeling those games as
matching. A checksum-pinned XMage source patch aligns London-mulligan timing
with the documented rules date; all required scenarios must complete in both
references. Changed receipts require investigation and independent review, while
unsupported comparisons and operational errors always fail.

## Incremental proof builds

`scripts/check-engine` uses Lean's own import scanner to schedule independent
proofs, with three concurrent compiler processes by default. Set
`MTG_LEAN_JOBS=1` for a serial local run. The workspace manifest
`.tools/lean-build.json` binds source and transitive import hashes, the toolchain,
external Lean artifacts and compiler products. Remove the manifest to force
a rebuild. A fresh integration clone receives neither the manifest nor any
project proof products. Extraction, coverage checks, both Lean audits and
the reference comparisons run on every verification.
