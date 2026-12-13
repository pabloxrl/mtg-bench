# Make the first game easy to reach

Help a curious visitor understand mtg-bench, choose two supported decks and play
a game. Keep this a small usability and documentation change. The two-deck
rules and completed research milestone already exist; do not expand gameplay.

## References, used selectively

- [uv README](https://github.com/astral-sh/uv) and
  [contribution guide](https://github.com/astral-sh/uv/blob/main/CONTRIBUTING.md):
  clear purpose, concrete benefits, installation and task-oriented examples;
  developer setup belongs in its own guide.
- [rust-analyzer architecture](https://rust-analyzer.github.io/book/contributing/architecture.html):
  explain the mental model, source entry points and important boundaries.
- [FastAPI first steps](https://fastapi.tiangolo.com/tutorial/first-steps/):
  reach a useful working result before introducing richer behavior.

Learn from their structure, not their wording or volume. Use as much as needed
and as little as possible. No new docs framework, website, branding assets,
dependency-manager migration, broad refactor or extra task runner is required.
Prefer existing tools; add a library only if it earns its cost for this scope.

## Deliverable

1. Rewrite README around a short purpose, practical benefits, prerequisites,
   clone/setup, deck selection and first game. Explain both deck styles and the
   current human-versus-bot interaction. Include a short real terminal example.
   Preserve an accurate scoped verification claim near the introduction, with
   detailed trust and abstraction boundaries linked rather than front-loaded.
   Consolidate repeated research sections and distinguish delivered capabilities
   from future work. Keep meaningful limits easy to find.
2. Provide an obvious way to list/inspect the two playable decks and choose both
   before starting. A small numbered terminal picker is sufficient. Keep explicit
   scriptable selection and existing play/demo/replay/bench invocations working.
   Help, invalid choices, EOF and noninteractive use must behave predictably;
   never require an interactive prompt for a fully specified command. Explain
   seed/default behavior and maintain the observation privacy boundary.
3. Keep the play-only path limited to Rust and platform build prerequisites.
   Do not require Lean/Aeneas, Bazel, Python research packages, model downloads,
   authentication or Symphony to play. Avoid installers that modify global
   machine configuration. Document actual setup failures and remedies plainly.
4. Add a concise CONTRIBUTING.md separating fast local feedback from full
   ./scripts/verify and the independent review/integration gate. Explain optional
   proof/research setup by linking existing guides. Both humans and agents use
   the same commands; don't duplicate policy or weaken gates.
5. Add a concise docs/architecture.md: how a game moves from a player observation
   through a typed action to the next state; actual source entry points; roles
   of kernel, engine, CLI, research, proofs and Symphony; generated vs maintained
   sources; why I/O and policies stay outside the rules core. Link to real files
   and use plain language. Link the guide from README and AGENTS.md as useful.

## Validation and boundaries

- Run documented play-only instructions from a clean source checkout with only
  their declared tools available; cached Rust installations/build artifacts are
  acceptable if disclosed. Record platform and what was actually tested; do
  not invent Windows/Linux compatibility or cold-install timing.
- Exercise both deck choices, mirrors, picker mistakes/EOF and explicit CLI
  paths; ensure gameplay can reach a real decision and terminate cleanly. Add
  focused behavioral regression coverage for new CLI behavior, not prose tests.
- Check new documentation links and commands. Full ./scripts/verify, genuine
  extraction/Lean audits and fresh independent review must pass on the delivered
  candidate. Preserve all prior verification requirements and evidence rules.
- Do not change runtime rules, extracted source, proof claims, deck definitions,
  card support, research dependencies, controller policy or queue. No Jumpstart,
  Standard mechanics, training/search, GUI, images or new format support here.
- Commit as pabloxrl and deliver through normal Symphony/local integration.
  Missing implementation or failed checks remain work to finish.
