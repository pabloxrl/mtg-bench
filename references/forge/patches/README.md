# Forge empty-attacker priority patch

This GPL-3.0-or-later source patch applies to pinned Forge commit
`9d1e21ce79daa7bae7c27d2b5f24376a1ac91198`. The upstream license is retained
at `third_party/forge/LICENSE`; original code belongs to Forge contributors.
The patch is original project work and is compiled into a separate class overlay;
the pinned submodule stays clean. Its exact SHA-256 is recorded in `references/pins.json`
and included in live execution identities.

The native phase handler suppresses all priority after an empty attacker
declaration. [Comprehensive Rules 508.2](https://media.wizards.com/2026/downloads/MagicCompRules%2020261106.txt)
gives the active player priority after declaring attackers, including when none
were declared. The patch grants this native window unconditionally. It does not
read scripted choices or alter spell legality, resolution or the stack. Explicit
passes and responses still go through the native controller and turn loop.

Live v2 empty-combat and strike-mirror regressions execute with this overlay.
Full repeatability, mutation detection and exact-candidate verification remain
separate required checks.

The same phase-handler overlay preserves normal combat-damage priority when
no combat damage is assigned (CR 510.3–510.4). The native handler previously
suppressed that window after all first-strike combatants died. The damage
assignment and application remain native; only suppression of priority changes.
The ordinary skip-damage-steps condition, determined at declare blockers, remains
unchanged. The strike mirror is a live regression for this boundary.
