# Second combat damage priority

This MIT-licensed patch applies to pinned XMage commit
51fb7aa9ae357806f3d56caa496e3053b1155853. The upstream license is retained in
the pinned source checkout. The patch is original project work, built as an
isolated class overlay with a checksum in references/pins.json.

[CR 510.3–510.4](https://media.wizards.com/2026/downloads/MagicCompRules%2020261106.txt)
requires priority in the second combat damage step even if all combatants died
in the first. XMage's noAttackers check otherwise skips that step. The patch
records the CR 508.8 skip decision when declare blockers begins in native game
state. Later combatant removal does not change it. The marker resets on each
combat's blocker-step check and is carried by native state copies. This also
preserves the normal damage window when responses remove combatants after
blockers. No scripted
choice or Rust expected state enters this decision. Native damage assignment,
state-based actions, priority and stack resolution remain responsible for play.

The strike mirror exercises the all-combatants-dead boundary. Live native
execution completes with identical outcomes and terminal-only discrepancies.
Repeated campaign execution and exact-candidate verification remain required.
