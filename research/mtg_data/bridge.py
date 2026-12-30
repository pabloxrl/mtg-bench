"""Offline, fail-closed link to the approved executable registry and compositions.

This is tested ingestion, not a new formally verified boundary or code generator.
A registry reference is not evidence that Lean was run by this command.
"""
import hashlib
import json
from pathlib import Path
import re

from . import catalog as c, experiments as e, snapshots as s

VERSION = "reviewed-registry-bridge-v2"
PIN = "data/engine-bridge.json"
PATTERNS = ("crates/engine/src/*.rs", "crates/engine/src/*.tsv", "crates/kernel/src/*.rs", "crates/*/Cargo.toml",
            "proofs/*.lean", "proofs/*.json", "proofs/*.sha256", "proofs/generated/*.lean",
            "proofs/generated/*.llbc")
FILES = ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "data/cards.json",
         "proofs/tool-pins.env", "proofs/lean-toolchain", "proofs/lakefile.toml",
         "proofs/required-theorems.txt", "proofs/required-supporting-lemmas.txt",
         "data/registry-source.json", "data/registry-reviewed.json", "scripts/compile-registry",
         "scripts/build_lean.py", "scripts/check-engine", "scripts/check-refinement", "scripts/check-coverage",
         "scripts/coverage_lib.py", "scripts/extract-engine", "scripts/extract-kernel",
         "scripts/check-proof-axioms.py", "scripts/check-proof-dependencies.py",
         "scripts/make-proof-audit.py", "scripts/make-proof-dependencies.py", "scripts/proof_dependencies.py")


def revision_files(root):
    root = Path(root)
    paths = {p for pattern in PATTERNS for p in root.glob(pattern)}
    paths.update(root / name for name in FILES)
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(paths)}


def contract(root):
    root = Path(root)
    pin = json.loads((root / PIN).read_text())
    if pin["version"] != VERSION or revision_files(root) != pin["revision_files"]:
        raise s.SnapshotError("Engine/proof revision changed; review bridge pins and rerun the complete refinement gate.")
    cards = pin["cards"]
    facts = json.loads((root / "data/cards.json").read_text())
    source = (root / "crates/engine/src/registry_data.rs").read_text()
    runtime = re.findall(r'Facts\s*\{\s*name:\s*"([^\"]+)".*?color:\s*Color::(Green|White|Red|Blue),\s*generic:\s*(\d+),\s*colored:\s*(\d+),\s*power:\s*(\d+),\s*toughness:\s*(\d+)', source, re.S)
    if not cards or len(cards) != len(runtime) or len(cards) != len(facts) or len({x["oracle_id"] for x in cards}) != len(cards):
        raise s.SnapshotError("Bridge requires every unique supported registry identity.")
    for i, (entry, fact, actual) in enumerate(zip(cards, facts, runtime)):
        game = entry["gameplay"]
        color = game["color_identity"][0]
        cost = fact["mana_cost"]
        generic = sum(int(n) for n in re.findall(r'\{(\d+)\}', cost))
        expected = (fact["name"], {"G": "Green", "W": "White", "R": "Red", "U": "Blue"}.get(color, "unsupported"), str(generic),
                    str(cost.count("{" + color + "}")), fact["power"] or "0", fact["toughness"] or "0")
        if actual != expected or entry["engine_id"] != i or entry["card_version"] != s.digest(game):
            raise s.SnapshotError(f"Runtime catalog mismatch for {fact['name']}; review required.")
        for field in ("name", "mana_cost", "type_line", "power", "toughness", "oracle_text"):
            if game.get(field) != fact[field]:
                raise s.SnapshotError(f"Pinned source {field} changed for {fact['name']}; review required.")
        land = game["type_line"].startswith("Basic Land — ")
        if (game.get("layout") != "normal" or game.get("card_faces") or any(k not in ("Flying", "Reach", "Vigilance", "Haste", "First strike", "Double strike", "Trample", "Deathtouch", "Lifelink") for k in game.get("keywords", []))
                or game.get("colors") != ([] if land else [color]) or game.get("color_identity") != [color]
                or game.get("cmc") != generic + int(expected[3])
                or (land and game.get("produced_mana") != [color])
                or not (game["type_line"].startswith("Basic Land — " if land else "Creature — ")
                        or game["type_line"] in ("Instant", "Sorcery"))):
            raise s.SnapshotError(f"Unsupported semantics in pinned card {fact['name']}.")
    coverage = json.loads((root / "proofs/coverage.json").read_text())
    if any(row["status"] != "proved-refinement" for row in coverage["rules"]):
        raise s.SnapshotError("Incomplete rule coverage; bridge requires established refinement.")
    return pin, coverage


def build(directory, root):
    """Export every approved definition or fail; other catalog cards remain unsupported."""
    pin, coverage = contract(root)
    meta = e.provenance(directory)
    if meta["status"] != "complete":
        raise s.SnapshotError("Bridge requires a complete catalog without quarantined records.")
    reviewed = json.loads((Path(root) / "data/registry-reviewed.json").read_text())
    teaching = {component["oracle_id"] for deck in ("green", "white")
                for component in reviewed["decks"][deck]}
    public = {component["oracle_id"] for deck, components in reviewed["decks"].items()
              if not deck.endswith("_internal") for component in components}
    output = []
    with c.connect() as db:
        c.attach(db, Path(directory))
        c.standard_view(db)
        for entry in pin["cards"]:
            matches = e.rows(db, "SELECT oracle_id,card_version,gameplay_json FROM cards WHERE oracle_id=? OR name=? ORDER BY oracle_id,card_version",
                             [entry["oracle_id"], entry["gameplay"]["name"]])
            if len(matches) != 1 or matches[0]["oracle_id"] != entry["oracle_id"] or matches[0]["card_version"] != entry["card_version"] or json.loads(matches[0]["gameplay_json"]) != entry["gameplay"]:
                raise s.SnapshotError(f"Missing, ambiguous or changed gameplay/identity: {entry['gameplay']['name']}; review required, no export produced.")
            legality = e.rows(db, "SELECT DISTINCT platform,status,observed_at,source_updated_at FROM standard_legality WHERE oracle_id=? AND card_version=? ORDER BY platform,status,observed_at,source_updated_at", [entry["oracle_id"], entry["card_version"]])
            output.append({"engine_id": entry["engine_id"], "name": entry["gameplay"]["name"],
                           "oracle_id": entry["oracle_id"], "card_version": entry["card_version"],
                           "implementation_status": "supported_two_deck" if entry["oracle_id"] in teaching else
                               "supported_registry_fixture" if entry["oracle_id"] in public else "supported_internal_fixture",
                           "standard_legality": legality,
                           "proof_status": "registered_refinement", "proof_reference": "proofs/coverage.json"})
    result = {"bridge_version": VERSION, "catalog": meta, "pin_hash": s.digest(pin),
              "runtime_proof_revision": s.digest(pin["revision_files"]),
              "revision_files": pin["revision_files"], "baseline_commit": pin["baseline_commit"],
              "proof": {"scope": coverage["scope"], "rules": coverage["rules"],
                        "excluded": coverage["excluded"], "trust": coverage["trust"],
                        "validation": "Registry references only; ./scripts/verify must pass on the delivered candidate. This command does not run Lean. Python bridge and Card::named are tested ingestion, not proved."},
              "cards": output, "other_cards": "unsupported; no engine ID or proof claim"}
    return {**result, "manifest_hash": s.digest(result)}


def inspect_card(directory, root, selector, require_supported=False):
    manifest = build(directory, root)
    result = e.query(directory, "card", selector)
    if len(result["rows"]["cards"]) != 1:
        raise s.SnapshotError("Ambiguous card; choose an exact Oracle identity and a catalog with one revision.")
    card = result["rows"]["cards"][0]
    match = next((r for r in manifest["cards"] if (r["oracle_id"], r["card_version"]) == (card["oracle_id"], card["card_version"])), None)
    if match:
        status = match
    else:
        with c.connect() as db:
            c.attach(db, Path(directory))
            c.standard_view(db)
            legality = e.rows(db, "SELECT DISTINCT platform,status,observed_at,source_updated_at FROM standard_legality WHERE oracle_id=? AND card_version=? ORDER BY platform,status,observed_at,source_updated_at", [card["oracle_id"], card["card_version"]])
        status = {"name": card["name"], "oracle_id": card["oracle_id"], "card_version": card["card_version"],
                  "implementation_status": "unsupported", "proof_status": "none", "standard_legality": legality,
                  "reason": "Outside the explicit approved registry; catalog presence, Standard legality and vector similarity do not implement or prove behavior."}
        if require_supported:
            raise s.SnapshotError(f"Unsupported engine import: {card['name']}. {status['reason']}")
    return {"bridge_manifest_hash": manifest["manifest_hash"], "catalog": manifest["catalog"], **status}
