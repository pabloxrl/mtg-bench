# Audit the expanded pool against Forge and XMage across all deck pairings

Run a strong differential campaign using actual pinned Forge and XMage against
the production Rust engine over the entire supported seven-deck pool. Extend
adapters to all new operations; no adapter may implement missing rules itself.
Match initial decks/library permutations, subsequent random outcomes and each
semantic player choice, not merely seeds or three unrelated bots. Record all
engine, rules, card, adapter and patch revisions. Retain full reproducible
private debug traces without leaking hidden state into player observations.

Required evidence:
- At least 20 deterministic complete scenarios for each of the 49 ordered deck
  pairings (980 three-engine games), with replayable actions/randomness; repeat
  a representative fixed subset twice for reproducibility. Use multiple simple
  legal choice policies and coverage-driven prefixes, not just identical passive
  games. Provision and run all engines; do not substitute cached fake receipts.
- Targeted reachable scenarios for every mechanic and applicable pairwise
  interaction in the committed inventory, plus risk-selected higher-order cases:
  damage-step keywords, damage/lifelink/lethal, stack responses/invalid targets,
  payments/activation, expiration/counters, simultaneous triggers/deaths/tokens,
  source-zone changes/last-known information and replacement ordering. Include
  negative/illegal actions, rejection atomicity and privacy as Rust gates even
  where reference adapters cannot express identical invalid submissions.
- Compare legal decisions and corresponding intermediate states, zones/order/
  identity, costs/mana, stack/targets, life/damage, counters/effective stats,
  combat and termination/winner/reason. State precisely which transient states
  map between engines. No omitted differing field may silently count as equal.
- Deliberate mutations of state, outcome and trace choices must produce nonzero
  exit and a useful first-divergence report; restore and reproduce afterwards.
- Investigate existing terminal-combat discrepancies and all new disagreements
  against the pinned official rules. Fix Rust/adapter mistakes, or document a
  narrowly justified normalization or independently reviewed upstream discrepancy
  with minimal reproducer and exact revision/fields. Never require wrong Rust
  behavior for majority agreement; never accept blanket expected mismatches.
- Publish counts for exact agreement, justified normalized agreement, upstream
  discrepancies and unresolved differences separately. No unexplained or
  untriaged divergence, unsupported selected mechanic, crash, timeout, skipped
  required scenario or truncated game may satisfy completion. Pin any exception
  to a minimal case/field/revision and fail on new or changed divergences.

Provide a reproducible full-campaign command and integrate it into the final
local verification gate so isolated integration reruns the real campaign; a
smaller smoke suite is only developer feedback. Keep compact manifests/reports
and counterexamples in Git, large traces/builds ignored. Add a concise report
with coverage and limitations: agreement is strong differential evidence, not
proof of official-rule correctness or exhaustive behavior. Preserve all Lean
and extraction audits, and require fresh independent review of discrepancy
handling as well as implementation. Complete missing implementation or proofs
found by this audit within the authorized expanded pool.

## Required delivery

Read docs/forty-card-expansion-plan.md and AGENTS.md. All shared acceptance in
the plan applies to this task: actual Rust/Lean refinement, initialized and
preserved composition conditions, explicit supported registry boundaries,
40-card decks only, focused/complete-game/reference regressions, full
./scripts/verify, fresh independent review and isolated controller integration.
Preserve earlier work and acceptance gates. Missing code, proofs, adapters or
failed checks are actionable work, not an operator blocker. Commit as pabloxrl.
