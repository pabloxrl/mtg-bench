"""Offline DuckDB exploration and reproducible, text-only experiment inputs."""
import json
import math
import re
from pathlib import Path

from . import catalog as c, snapshots as s

FEATURE_VERSION = "structured-v1"
TEMPLATE = {
    "version": "full-card-v1",
    "fields": list(c.GAME_FIELDS),
    "face_fields": [k for k in c.FACE_FIELDS if k != "oracle_id"],
    "encoding": "ordered labeled canonical JSON values; absent=<missing>; null=null",
    "name_ablation": "omit name fields; replace exact card/face names in rules text with <name>",
}
PLATFORMS = ["paper", "mtgo", "arena_format_unspecified", "unspecified"]


def rows(db, sql, params=None):
    cursor = db.execute(sql, params or [])
    names = [col[0] for col in cursor.description]
    return [dict(zip(names, row)) for row in cursor.fetchall()]


def provenance(directory):
    manifest = c.inspect_catalog(directory)
    return {"catalog_id": manifest["catalog_id"], "snapshot_id": manifest["source"]["snapshot_id"],
            "observed_at": manifest["source"]["fetched_at"],
            "dataset_hash": s.digest(manifest), "status": manifest["status"],
            "quarantined_records": manifest["tables"]["quarantine"]["rows"]}


def cohort(db, platform):
    c.standard_view(db)
    db.execute("""CREATE TEMP TABLE cohort AS SELECT c.* FROM cards c WHERE EXISTS
        (SELECT 1 FROM standard_legality l WHERE l.oracle_id=c.oracle_id
         AND l.card_version=c.card_version AND l.status='legal' AND l.platform=?)""", [platform])


def query(directory, kind, selector=None, platform="paper", other=None):
    if platform not in PLATFORMS:
        raise s.SnapshotError("Choose a documented platform: " + ", ".join(PLATFORMS))
    meta = provenance(directory)
    with c.connect() as db:
        c.attach(db, Path(directory))
        cohort(db, platform)
        if kind in ("card", "faces"):
            if not selector:
                raise s.SnapshotError("Supply --card with an exact name or Oracle ID (names may match multiple identities).")
            cards = rows(db, "SELECT * EXCLUDE(gameplay_json,source_hash,source_record) FROM cards WHERE oracle_id=? OR name=? ORDER BY oracle_id,card_version", [selector, selector])
            if not cards:
                raise s.SnapshotError(f"No card {selector!r} in this pinned catalog; use query standard or a recorded Oracle ID.")
            faces = rows(db, """SELECT f.* EXCLUDE(raw_json,content_hash) FROM faces f JOIN cards c
                USING(snapshot_id,oracle_id,card_version) WHERE c.oracle_id=? OR c.name=?
                ORDER BY oracle_id,card_version,face_index""", [selector, selector])
            result = {"cards": cards, "faces": faces} if kind == "card" else faces
        elif kind == "standard":
            result = rows(db, "SELECT oracle_id,card_version,name FROM cohort ORDER BY oracle_id,card_version")
        elif kind == "distributions":
            result = {field: rows(db, f"SELECT {field}, count(*) AS cards FROM cohort GROUP BY {field} ORDER BY {field} NULLS FIRST")
                      for field in ("cmc", "colors", "color_identity", "type_line")}
        elif kind == "compare":
            if other is None:
                raise s.SnapshotError("Supply --other with a second archived catalog directory.")
            meta["other"] = provenance(other)
            db.read_parquet(str(Path(other) / "cards.parquet")).create_view("other_cards")
            # Compare sets of observed revisions, including multiple versions per identity.
            result = rows(db, """WITH old AS (SELECT oracle_id,list(card_version ORDER BY card_version) versions FROM cards GROUP BY oracle_id),
                new AS (SELECT oracle_id,list(card_version ORDER BY card_version) versions FROM other_cards GROUP BY oracle_id)
                SELECT coalesce(old.oracle_id,new.oracle_id) oracle_id,old.versions old_versions,new.versions new_versions,
                CASE WHEN old.oracle_id IS NULL THEN 'added' WHEN new.oracle_id IS NULL THEN 'removed' ELSE 'changed' END change
                FROM old FULL JOIN new USING(oracle_id) WHERE old.versions IS DISTINCT FROM new.versions ORDER BY oracle_id""")
        else:
            raise s.SnapshotError("Unknown query; use query --help.")
    return {**meta, "query": kind, "platform": platform,
            "cohort_rule": "any archived printing of this revision reported Standard legal on selected platform; not independently verified",
            "rows": result}


def representation(game, exclude_name=False):
    """Return exact text and a cache key bound to the template, options and input."""
    names = sorted({obj.get("name") for obj in [game] + (game.get("card_faces") or []) if obj.get("name")}, key=lambda v: (-len(v), v))
    def block(obj, fields):
        lines = []
        for field in fields:
            if exclude_name and field == "name":
                continue
            value = obj.get(field)
            if exclude_name and field == "oracle_text" and isinstance(value, str) and names:
                value = re.sub("|".join(re.escape(n) for n in names), "<name>", value)
            lines.append(field + ": " + (c.text_json(value) if field in obj else "<missing>"))
        return lines
    lines = ["Card"] + block(game, TEMPLATE["fields"])
    for index, face in enumerate(game.get("card_faces") or []):
        lines += [f"Face {index}"] + block(face, TEMPLATE["face_fields"])
    text = "\n".join(lines) + "\n"
    template_hash = s.digest({"template": TEMPLATE, "exclude_name": exclude_name})
    return {"text": text, "template_hash": template_hash,
            "input_hash": s.digest({"template_hash": template_hash, "text": text})}


def structured(obj, fields):
    fields = [k for k in fields if k not in ("name", "oracle_text", "oracle_id")]
    values = {k: obj.get(k) for k in fields}
    # Absence and explicit null are independently observable; empty values are present.
    result = {"values": values, "missing": {k: obj.get(k) is None for k in fields},
              "absent": {k: k not in obj for k in fields}}
    numeric, symbolic = {}, {}
    for k in ("power", "toughness", "loyalty", "defense", "hand_modifier", "life_modifier"):
        if k not in fields:
            continue
        v = obj.get(k)
        number = float(v) if isinstance(v, str) and re.fullmatch(r"[+-]?\d+(?:\.\d+)?", v) else None
        numeric[k] = number if number is not None and math.isfinite(number) else None
        symbolic[k] = v is not None and numeric[k] is None
    result.update(numeric=numeric, numeric_missing={k: v is None for k, v in numeric.items()}, symbolic=symbolic)
    result["mana_symbols"] = None if obj.get("mana_cost") is None else re.findall(r"\{([^{}]+)\}", obj["mana_cost"])
    return result


def features(directory, exclude_name=False):
    meta = provenance(directory)
    with c.connect() as db:
        c.attach(db, Path(directory))
        records = rows(db, "SELECT oracle_id,card_version,gameplay_json FROM cards ORDER BY oracle_id,card_version")
    output = []
    for row in records:
        game = json.loads(row.pop("gameplay_json"))
        output.append({**row, "structured": structured(game, c.GAME_FIELDS),
                       "faces": [{"face_index": i, **structured(face, c.FACE_FIELDS)} for i, face in enumerate(game.get("card_faces") or [game])],
                       **representation(game, exclude_name)})
    artifact = {**meta, "feature_version": FEATURE_VERSION, "template": TEMPLATE,
                "exclude_name": exclude_name, "cards": output}
    return {**artifact, "artifact_hash": s.digest(artifact)}


def splits(directory, seed, test_fraction=0.2):
    if not math.isfinite(test_fraction) or not 0 < test_fraction < 1:
        raise s.SnapshotError("--test-fraction must be finite and strictly between 0 and 1.")
    meta = provenance(directory)
    with c.connect() as db:
        c.attach(db, Path(directory))
        members = rows(db, """SELECT oracle_id,card_version,printing_id FROM printings
            ORDER BY oracle_id,card_version,printing_id""")
        faces = rows(db, "SELECT oracle_id,card_version,face_index FROM faces ORDER BY oracle_id,card_version,face_index")
    identities = sorted({r["oracle_id"] for r in members})
    assignments = {identity: ("test" if int(s.digest(["identity-sha256-v1", seed, identity]), 16) < int(test_fraction * 2**256) else "train") for identity in identities}
    artifact = {**meta, "split_version": "identity-sha256-v1", "seed": seed, "test_fraction": test_fraction,
                "assumptions": "Oracle ID defines gameplay identity across revisions/printings/faces. No temporal or functional-equivalence claim. Hash threshold gives approximate proportions; small cohorts can have empty partitions.",
                "assignments": assignments, "printings": members, "faces": faces}
    return {**artifact, "manifest_hash": s.digest(artifact)}


def walkthrough(directory, platform="paper", other=None):
    """Executable walkthrough with deterministic sample selection for any catalog."""
    with c.connect() as db:
        c.attach(db, Path(directory))
        first = db.execute("SELECT oracle_id FROM cards ORDER BY oracle_id LIMIT 1").fetchone()
        multi = db.execute("SELECT oracle_id FROM faces GROUP BY oracle_id,card_version HAVING count(*)>1 ORDER BY oracle_id LIMIT 1").fetchone()
    if not first:
        raise s.SnapshotError("Walkthrough needs at least one accepted card; inspect quarantine or choose another catalog.")
    feature_artifact = features(directory)
    split = splits(directory, 42)
    return {"inspect": query(directory, "card", first[0]),
            "standard": query(directory, "standard", platform=platform),
            "distributions": query(directory, "distributions", platform=platform),
            "multiface": query(directory, "faces", multi[0]) if multi else {"rows": [], "note": "No multiface records in this archive."},
            "comparison": query(directory, "compare", other=other or directory),
            "features": {"count": len(feature_artifact["cards"]), "artifact_hash": feature_artifact["artifact_hash"]},
            "split": {"manifest_hash": split["manifest_hash"], "counts": {part: list(split["assignments"].values()).count(part) for part in ("train", "test")}}}


def fixture_catalog(input_file, output):
    """Import a local JSONL fixture through the real snapshot and catalog pipeline."""
    import gzip

    data = gzip.compress(Path(input_file).read_bytes(), mtime=0)
    date = "2026-01-01T00:00:00+00:00"
    class LocalFixture:
        def fetch(self, url, target, limit):
            target.write_bytes(data)
            return {"bytes": len(data), "attempts": 1}
    source = {"type": "default_cards", "id": "offline-fixture", "updated_at": date,
              "compressed_size": len(data),
              "jsonl_download_uri": "https://data.scryfall.io/default-cards/offline-fixture.jsonl.gz"}
    manifest = s.import_source(Path(output) / "sources", source, LocalFixture())
    result = c.normalize(Path(output) / "sources", manifest["snapshot_id"], Path(output) / "catalogs")
    return {"directory": str(Path(output) / "catalogs" / result["catalog_id"]), **result}
