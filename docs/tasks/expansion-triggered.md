# Add triggers, tokens, counters and required shared effect semantics

Implement reusable event-driven abilities for enters-the-battlefield and death
triggers, including event capture, trigger ownership, proper placement/ordering,
target/choice timing, simultaneous triggers and source disappearance. Support
typed token definitions/creation and +1/+1 counters through real cards. Model
token zone behavior, new-object identity and needed last-known information.
Implement selected static/continuous and replacement/prevention effects needed
by the chosen pool using explicit ordering/application semantics, including at
least one real static/continuous ability and one real replacement/prevention
ability to exercise the shared representation. Choose simple bounded examples;
full arbitrary layers/replacements or every trigger template are not claimed.
Address repeated triggers, loops and resource growth without silently truncating
or retaining invalid finite-deck/capacity proofs. Add complete 40-card fixtures,
focused cross-family interactions and actual extracted composition proofs.
Every event/effect must execute in the Rust engine and real references, not only
in a model or test adapter. Reject unimplemented compositions explicitly.

## Required delivery

Read docs/forty-card-expansion-plan.md and AGENTS.md. All shared acceptance in
the plan applies to this task: actual Rust/Lean refinement, initialized and
preserved composition conditions, explicit supported registry boundaries,
40-card decks only, focused/complete-game/reference regressions, full
./scripts/verify, fresh independent review and isolated controller integration.
Preserve earlier work and acceptance gates. Missing code, proofs, adapters or
failed checks are actionable work, not an operator blocker. Commit as pabloxrl.
