# GH-37 token identity proof pilot

The two proof bodies in TokenIdentity.lean came from separate read-only sessions.
A third session checked the statements for vacuity. One integrator inspected
the responses and linked them to TokenObjects.exact_objects in TokenIdentityBridge.
Symphony retains exclusive ownership of the issue and final integration.

To repeat the experiment, run `python3 scripts/proof_team/dispatch.py .nv-evidence/new-run`
with an unused directory, inspect the review and both proposals, then run
`python3 scripts/proof_team/assemble.py .nv-evidence/new-run`. Review staged
source before compiling anything. Proposals cannot change the approved baseline.
For amendments, have an independent reviewer check the exact statement, rule
or engineering requirement, satisfiable example and reason for the change.
Record that review before repinning source hashes in the controller and checkout.
Never automatically accept new hashes. Do not edit the controller from a worker.

The local gate uses Lean 4.36 fresh exports and the default kernel. Only reviewed
sources are pinned. The negative control also checks one deterministic change to
the pinned source. The host compiles inputs outside a Linux sandbox, so this is
a regression check for trusted code, not adversarial isolation. The comparator
covers fresh, bounded and witness. The normal Aeneas build and axiom audit cover
the bridge. The witness is arithmetic, not proof of game reachability.
The duplicate-ID regression runs in a throwaway Cargo workspace.

For subsequent mechanics, record the applicable published rule and card text
separately from engine choices such as the 240-ID budget. Give a reachable
game example, test a deliberately wrong outcome, and independently review the
statement before proof search. Keep unsupported cases explicit. Agents write
and repair proofs. Escalate unresolved product choices, not ordinary proof work.

## Automatic issue assistance

The repository supervisor starts schedule.py for queue and individual launches.
The scheduler waits for an active session in the expected workspace and a
nonempty acceptance file. It never sets labels or changes the dependency graph.
The owner writes the acceptance and remains the only source integrator.

GH-37 splits global identity and single-target counting. GH-38 splits deck
inventory and regression design. GH-39 splits schedule coverage and engine
parity. Other issues under 400 characters of context stay serial. For larger
issues a planner may return no work or one independent pair. Two read-only
sessions share a snapshot, then a separate critic reviews their proposals.
Only the owner edits source. Keep the shared Lean build at three jobs.

## Successive proof rounds

While working on a proof, queue two independent, precise obligations at a time.
Write a temporary file and rename it to a new lowercase name under
`.nv-evidence/proof-requests/` ending in `.json`. Use a new name for repairs.
For example:

```json
{"tasks":["Derive the per-seat power inequality using the recipe bound. State all required hypotheses.",
          "Derive the damage-step clock bound given a per-step cap of 194. Check both phase branches."],
 "files":["proofs/SharedPowerBound.lean","proofs/SharedCombatClock.lean"]}
```

Include the exact intended statements and dependencies when available. Choose
1–6 direct Lean modules totaling at most 60,000 characters. Continue independent
work. Review `.nv-evidence/proof-result-*.md` after milestones and before
delivery. Only review status includes drafts. Check against current inputs,
compile accepted proofs, inspect axioms, connect premises to actual reachable
states and record adopted and rejected contributions in the workpad with round
ID and elapsed time. Submit the next independent pair when obligations change.
Never run helper text directly or accept a weakened specification.

For GH-37 and GH-38 the scheduler can also plan a pair from a changed workpad,
unchecked acceptance items and recent Shared module excerpts when capacity
permits. Explicit requests take priority. A controller journal under
`.runtime/parallel/GH-N/rounds` preserves inputs, timing, results and duplicate
guards across restarts. Interrupted IDs stay consumed. Advisory rounds take at most four
model calls (240 seconds each), two concurrent. They do not build or edit.
Only the same live issue session can receive reviewed drafts. The owner must
recheck inputs because source can change after publication.

A separate critic reviews each pair. For GH-37, publication also requires the
existing pinned TokenIdentity comparator to pass. That check covers only the
pilot statements. New contextual drafts remain unverified until individually
reviewed, compiled and audited by the owner. Preserve full verification,
independent review and the integration controller's exact-candidate checks.

## Compiled proof pairs

For implementation work prefer a compiled request. Keep review-only requests
for open-ended design or checking existing proofs. Supply the same tasks and
files as above, plus two exact theorem signatures and direct local imports.
For example, the following illustrates the schema with small sanity checks.

```json
{"tasks":["Prove the allocation count at zero.","Show the empty allocation has no members."],
 "files":["proofs/SharedPotential.lean"], "imports":["SharedPotential"],
 "goals":["theorem emptyCount (xs : List Nat) (h : xs = []) : xs.length = 0",
          "theorem emptyMember (n : Nat) : n ∉ ([] : List Nat)"]}
```

Include every direct import in files. Use fully qualified project names,
except for the opened Aeneas, Aeneas.Std and mtg_engine namespaces. Use
distinct theorem names without proof bodies, attributes or commands. Choose
stable dependencies that already have local compiled modules. The owner
should work on other files while a pair runs.

The macOS controller takes a private copy of local compiled imports, checks
source and binary fingerprints, and assigns separate scratch directories.
Two workers propose tactics, each with a single-threaded Lean check and up
to two repairs from diagnostics. This costs up to seven model calls per
round including the independent critic. The model supplies text only. The
controller calls a fixed Lean 4.36 installation under sandbox-exec with no
network or file writes. Missing imports, tools or sandbox support fail closed.
The existing pilot comparator has its own separate trust boundary.

Read proof-result-*.md. On review status, accepted modules are available in
the matching .nv-evidence/proof-modules-request-*/ directory. Inspect each
statement and its uses before integrating. Copy or adapt the theorem into
the appropriate production module and namespace. Recheck against current
sources, register the coverage and record adopted names and timings. Never
import directly from evidence. A local pass means elaboration with cached
dependencies and an axiom check. Only authoritative rebuild, audit, full
verification and independent integration can establish release readiness.


## Adaptive scheduling

The scheduler checks capacity before each round and polls every 15 seconds
while idle. Only one round runs at once. The owner and authoritative build
continue independently. Each round keeps its initial concurrency until done.
Read .runtime/parallel/GH-N/capacity.json for the most recent decision and
rounds/<id>/admission.json for the original sample. Times are Unix seconds.
Intervals are measured from the prior dispatch. There is no daily count cap.

- With spare capacity, run two workers. Space explicit rounds 90 seconds
  apart if multiple requests are waiting, otherwise 180 seconds. Automatic
  planning waits at least 30 minutes.
- At one-minute load per logical CPU of 1 or more, elevated or unknown
  memory pressure, or 75% model usage, use one worker. Space explicit
  rounds five minutes apart and automatic planning one hour apart.
- With no usage signal, allow only explicit work at ten-minute intervals
  with one worker. From 85% usage, use fifteen minutes and skip planning.
- At 95% model usage, critical memory pressure or load per CPU of 2.5 or
  more, defer new work without consuming request IDs. Resume on recovery.

Use the higher of Symphony's primary and secondary usage percentages.
If the API omits them, read the latest matching issue update from the last
512 KiB of a recently updated controller log. These are local scheduling
defaults. Transient status API errors are retried twice. An inactive or
changed issue session still prevents publication.
