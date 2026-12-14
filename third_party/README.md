# Optional reference engines

Normal `cargo run -p mtg-cli` does not use these checkouts or Java.

From a clean checkout, with Git, curl and Python 3.12 or newer:

```sh
./scripts/reference-setup --build
```

This provisions sparse, pinned Git submodules and checksum-checked Temurin JDK
17.0.21.1+2 and Maven 3.9.9 under ignored `.tools/references`. It builds only the
upstream modules needed by the headless harnesses. Maven dependencies are cached
locally there. First setup requires network access. No GUI or card-art service
is used. `--sources-only` skips Java/Maven; without `--build`, tools are installed
but compilation is skipped. Existing dirty source trees are refused, not reset.

Exact source commits, upstream URLs, tool download URLs and archive checksums
are in [references/pins.json](../references/pins.json). The gitlinks must agree
with that manifest. Sources are fetched with shallow history and blob filtering;
sparse patterns omit media files. Build outputs and caches are not committed.

- XMage: `xmage`, MIT; original `xmage/LICENSE.txt` is preserved.
- Forge: `forge`, GPL-3.0; original `forge/LICENSE` is preserved. Forge-specific
  derivative adapters/patches must retain applicable GPL licensing. Subprocess
  communication does not remove obligations for derivative code.

Our harnesses belong under `references/`, outside these upstream trees. Any
required upstream patch must be stored with provenance and a hash, then applied
reproducibly in a build copy; never deliver unexplained dirty submodule edits.
The XMage [London timing patch](../references/xmage/patches/README.md) is
checksum-pinned and compiled outside the clean submodule; reports identify it.
Engine agreement supplements the existing Rust-to-Lean refinement evidence; it
is not proof of compliance with every official rule. Rules-version differences
and disagreements must be retained for triage, never resolved by majority vote.

Setup/build alone is **not** a three-engine comparison pass. Run
`./scripts/reference-compare` for live comparisons, and see
[the protocol, scenarios and known discrepancies](../references/README.md).
The full regression gate is `./scripts/reference-validation --setup`.
