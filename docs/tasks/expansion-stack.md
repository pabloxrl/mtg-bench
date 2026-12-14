# Introduce explicit priority, stack, targets and payment semantics

Replace the previously collapsed interaction model with actual shared priority
and stack semantics for the selected rules scope. Define passes, APNAP-related
turn/decision ownership, spell casting/payment legality and rollback, targets
chosen at the proper time, mana pool/payment choices and emptying, state-based
action timing, and resolution. Integrate creature casting and existing combat
windows with the model; mana abilities must use their proper special handling.
Target legality is checked both when chosen and at resolution as applicable;
handle all-targets-illegal versus partially legal resolution correctly.
Keep observations and legal action masks private to the deciding player.
Generalize extraction/proofs and adapt reference synchronization to actual
priority rather than hiding new choices under the old abstraction. Preserve
scripted CLI and bot progress with explicit deterministic legal policy choices.
Add fully supported internal real-card scenarios exercising stack responses;
no partially proved public spell pool is required before the next stage.

## Required delivery

Read docs/forty-card-expansion-plan.md and AGENTS.md. All shared acceptance in
the plan applies to this task: actual Rust/Lean refinement, initialized and
preserved composition conditions, explicit supported registry boundaries,
40-card decks only, focused/complete-game/reference regressions, full
./scripts/verify, fresh independent review and isolated controller integration.
Preserve earlier work and acceptance gates. Missing code, proofs, adapters or
failed checks are actionable work, not an operator blocker. Commit as pabloxrl.
