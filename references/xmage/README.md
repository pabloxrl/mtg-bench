# XMage harness

MIT-licensed original harness code. It invokes pinned XMage `TwoPlayerDuel`,
`PlayerImpl.playLand`, `PlayerImpl.cast`, mana activation and the normal turn loop.
The scripted player replaces decisions, not rules. It uses upstream card classes.
Unhandled choices fail explicitly. Native state is normalized and compared by
the separate Python runner. The pinned London-mulligan timing incompatibility
is explicitly unsupported; see the parent protocol README.
