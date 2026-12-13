# Compare real games with XMage and Forge

After the human-onboarding milestone, add checked-out reference engines and run
the same controlled game through mtg-bench, XMage and Forge. Compare intermediate
states and outcomes. Start with the existing green/white decks and mirrors.

## Checked-out references

- XMage: https://github.com/magefree/mage (upstream MIT license).
- Forge: https://github.com/Card-Forge/forge (upstream GPL-3.0 license).

Use pinned Git submodules under third_party/xmage and third_party/forge unless
actual build constraints justify another equally reproducible source checkout.
Record exact commits, upstream URLs, toolchains and build commands. Preserve
upstream license/notice files and keep upstream code distinguishable from our
code. Keep engine-specific adapters separate, use subprocess communication and
preserve applicable licensing for derivative adapter/patch code. Do not copy
upstream engine logic into our Rust rules or relabel third-party code as ours.

Provide an explicit reference-setup command and a concise third-party README.
Normal play must still work without initializing submodules or installing Java.
No GUI automation, card-art downloads, screenshots, image models or media assets
are needed for comparisons. Do not upload build outputs or full Git histories.
Pin source, not a moving release name. Make clean-checkout setup reproducible.

## Real reference execution

Inspect each pinned engine's existing headless/test facilities. Implement thin
adapters that actually invoke its rules engine; test doubles or adapter-written
rules do not count as cross-engine validation. If no suitable public interface
exists, implement a small explicit test harness against the source. Keep any
necessary upstream changes reproducible as reviewed patches, with their own
provenance and hashes, not unrecorded dirty submodule edits.

Use a documented versioned scenario/action protocol. Supply identical deck
contents, initial player, starting life, library permutations and all subsequent
random outcomes including mulligan shuffles. Sharing an integer seed across
different RNG implementations is insufficient. Assign stable per-copy card IDs
and explicitly map reference-generated object IDs. Relay the same semantic
choices; do not compare three independently deciding bots. Account for explicit
mana payment, priority, spell resolution and incremental combat declarations.

Run all three engines for each scenario, advancing them to equivalent observable
checkpoints. Compare life, active/deciding player, phase/turn, zones and card
identities, counts/order where meaningful, tapped state, summoning eligibility,
damage, combat relationships and termination/winner/reason. Full-state debug
comparison may include hidden zones but must not leak them to policy/player
interfaces. Explain which fields are compared and why each normalization is
sound. Never hide a real disagreement by dropping fields or forcing state to
match. Use the existing documented mana/priority abstractions deliberately;
raw step counts and reference-only transient states need not be equal.

Reconcile pinned engines' rules/card revisions with our stated rules date,
especially combat damage allocation. A semantic/version mismatch is a visible
unsupported comparison or discrepancy, not an automatic pass. An unavailable
engine, timeout, crash, unsupported mapping or premature truncation cannot be
reported as matching games. Capture reference errors and reproducible traces.

## Acceptance

- One documented local command sets up the optional references; another runs
  real three-engine comparisons for the existing decks. Both intermediate-state
  and terminal-outcome checks are exercised, not merely startup or final wins.
- Deterministic complete games for all four ordered deck pairings; targeted
  scenarios for mulligans, colored payment/land limits, sickness/untap, multiple
  blockers/damage allocation, simultaneous deaths, cleanup, lethal and deck-out.
  Add focused coverage where these reveal missing adapter behavior. Distinguish
  complete games from targeted state fixtures and report scenario coverage.
- A deliberate trace/comparison mutation must yield a nonzero result and a
  useful first-divergence report: scenario, action prefix, checkpoint, differing
  fields and all pinned engine/adapter identities. Successful reruns reproduce
  the same comparison results. Keep small text fixtures and receipts in source;
  large artifacts remain ignored. No image data.
- Make the adapter protocol and scenario suite reusable for future decks. Each
  future deck must extend applicable scenarios and cross-engine regressions,
  alongside Rust tests and actual Rust-to-Lean proofs required by AGENTS.md.
- Preserve existing full ./scripts/verify and independent-review requirements.
  Add an explicit local reference-validation gate for this delivery so a passing
  default test suite cannot substitute for actually running XMage and Forge.
  Ensure isolated integration can provision the pinned optional sources/tools
  and rerun required comparisons. Update setup/build plumbing only as necessary;
  do not weaken evidence, merge, acceptance or proof checks.
- Document that differential testing supplements formal refinement. Agreement
  is evidence, not proof that three implementations follow all official rules.
  Retain disagreements for triage; do not change Rust semantics to majority vote.

Missing adapters, build prerequisites or scenario coverage are implementation
work to resolve. New playable cards, format expansion, training algorithms and
GUI work are outside this milestone. Commits use pabloxrl and delivery goes
through Symphony's local verification, independent review and integration.
