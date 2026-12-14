# Forge harness

Files in this directory are GPL-3.0-or-later. The upstream GPL text is preserved
at `third_party/forge/LICENSE`. `RejectingController.java` and
`RejectingCosts.java` derive API signatures/imports from Forge's
`forge-game/src/main/java/forge/game/player/PlayerController.java` and
`forge-game/src/main/java/forge/game/cost/ICostVisitor.java` at commit
`9d1e21ce79daa7bae7c27d2b5f24376a1ac91198` (Forge Team contributors).
Their method bodies are original fail-closed harness scaffolding; they do not
implement game rules or choose actions. Supported callbacks must be explicitly
overridden to relay scenario choices. Any other callback fails the run.

No Forge logic is copied into Rust. These adapters run as a separate JVM.
