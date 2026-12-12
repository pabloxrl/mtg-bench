# Working on mtg-bench

Build a small, understandable Magic: The Gathering research engine. Read docs/first-milestone.md before coding.

- Use Rust for the engine. Keep the deterministic rules core independent of terminal I/O, policies, clocks, networking, and logging. Use safe Rust; measure performance rather than promising it.
- Cargo is the friendly local entry point; Bazel is the monorepo build graph. Both must build and test the same sources. Pin tools and dependencies. Keep future simulation/training adapters outside the rules core.
- Prefer plain language, helpful errors, named cards, short runnable examples, and a README a curious human can enjoy. Distinguish implemented features from plans.
- Maintain a precise rules scope and tests for edge cases. Unsupported cards must be rejected explicitly. Never silently approximate a supported rule.
- Lean specifications and verified Rust are different claims. Only call Rust verified when extraction from the current source and its refinement proofs actually pass. No sorry, admitted axioms, or invented generated code.
- Every commit must use name pabloxrl and email 3399745+pabloxrl@users.noreply.github.com. Configure this locally in each checkout. Never use a corporate identity.
- Use nv-symphony issue branches and its verification and independent review helpers. Workers may push and create PRs. Local checks, not CI, gate integration. The repository integration controller may merge a reviewed exact candidate after rerunning local checks; workers do not bypass the controller.
- Run ./scripts/verify. Record actual commands/results, performance measurement conditions, and remaining proof coverage. Preserve existing work. Do not weaken tests to get a pass.
- Do not copy personal vault content, local account information, secrets, or internal infrastructure into this public repo.

On resume, read `.nv-evidence/integration-feedback.json` if present. A stale delivery is automatically returned to readiness: integrate the current main, fix the reported failure, and rerun verification and independent review before delivering again.
