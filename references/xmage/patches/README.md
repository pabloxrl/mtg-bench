# XMage London mulligan rules-date patch

`london-bottom-after-redraw.patch` is a local MIT-licensed modification of
`Mage/src/main/java/mage/game/mulligan/LondonMulligan.java` from XMage commit
`51fb7aa9ae357806f3d56caa496e3053b1155853`. Original provenance:
https://github.com/magefree/mage. The upstream MIT license is preserved in
`third_party/xmage/LICENSE.txt`; a copy accompanies this patch as `LICENSE.txt`.
Local modification copyright (c) 2026 pabloxrl.

The pinned implementation explicitly follows digital-product practice, bottoming
only on Keep. CR 103.5 in the repository's November 6, 2026 rules contract requires
bottoming after each redraw, before the next declaration round. This patch moves
the existing native bottom-choice/zone-move loop to that boundary. It adds no
adapter-written shuffling, drawing, bottoming, or other game-rule implementation.
The inherited declaration loop and native counters remain in use. Free mulligans
retain their zero debt. `endMulligan` no longer bottoms an already reduced hand.

`references/pins.json` records the exact patch SHA-256 and source path. Setup and
each comparison check that hash, copy the pinned source to a temporary directory,
apply the patch with Git, and compile it against the pinned engine. The resulting
class directory precedes the original engine classes. The original submodule
stays clean, and every comparison report identifies the source pin and patch.
Generated patched sources/classes are never committed. This is explicitly
**patched XMage**, not an unmodified-upstream agreement claim.

Live regression scenarios take one and two successive mulligans for each player,
including exact reshuffle permutations and one/two bottom choices, then complete
the games. The gate requires completed execution in both references; unsupported
mappings or rules revisions fail it. Terminal debug-state discrepancies remain
visible and are unrelated to this patch.
