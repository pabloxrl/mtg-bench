"""Versioned text-only Parquet observations from one verified immutable snapshot."""
from datetime import datetime
import gzip
import hashlib
import math
from pathlib import Path
import re
import tempfile

import duckdb

from . import snapshots as s

VERSION = 1
NORMALIZER = "scryfall-text-v2"
# Exact projection hashed as a rules revision, independent of price/printing/legality.
GAME_FIELDS = ("name", "layout", "mana_cost", "cmc", "type_line", "oracle_text",
               "power", "toughness", "loyalty", "defense", "colors", "color_identity",
               "color_indicator", "keywords", "produced_mana", "hand_modifier",
               "life_modifier")
FACE_FIELDS = ("name", "mana_cost", "cmc", "type_line", "oracle_text", "power",
               "toughness", "loyalty", "defense", "colors", "color_indicator", "oracle_id")
ART = re.compile(r"^card_back_id$|image|artwork|(?:^|_)art(?:_|$)|illustration|artist|watermark|^full_art$|^frame(?:_|$)|^border_color$", re.I)
TEXT = "VARCHAR"
BASE = {"snapshot_id": TEXT}
RULES = {k: TEXT for k in ("name", "mana_cost", "type_line", "oracle_text", "power", "toughness", "loyalty", "defense")}
RULES.update({"colors": "VARCHAR[]", "color_identity": "VARCHAR[]", "cmc": "DOUBLE",
              "power_numeric": "DOUBLE", "toughness_numeric": "DOUBLE"})
SCHEMAS = {
    "cards": {**BASE, "oracle_id": TEXT, "card_version": TEXT, "layout": TEXT, **RULES,
              "gameplay_json": TEXT, "source_printing_id": TEXT, "source_record": "BIGINT", "source_hash": TEXT},
    "faces": {**BASE, "oracle_id": TEXT, "card_version": TEXT, "face_index": "INTEGER", **RULES,
              "raw_json": TEXT, "content_hash": TEXT},
    "printings": {**BASE, "printing_id": TEXT, "oracle_id": TEXT, "card_version": TEXT,
                  "set_code": TEXT, "collector_number": TEXT, "lang": TEXT, "released_at": TEXT,
                  "games": "VARCHAR[]", "raw_json": TEXT, "content_hash": TEXT,
                  "source_record": "BIGINT", "source_hash": TEXT},
    "legalities": {**BASE, "printing_id": TEXT, "oracle_id": TEXT, "card_version": TEXT,
                   "format": TEXT, "status": TEXT, "raw_status": TEXT,
                   "platform_scope": TEXT, "observed_at": TEXT, "source_updated_at": TEXT,
                   "content_hash": TEXT},
    "quarantine": {**BASE, "source_record": "BIGINT", "printing_id": TEXT,
                   "source_hash": TEXT, "reason": TEXT},
}
KEYS = {"cards": ("snapshot_id", "oracle_id", "card_version"),
        "faces": ("snapshot_id", "oracle_id", "card_version", "face_index"),
        "printings": ("snapshot_id", "printing_id"),
        "legalities": ("snapshot_id", "printing_id", "format"),
        "quarantine": ("snapshot_id", "source_record")}


def text_json(value):
    return s.canonical(value).decode()


def scrub(value):
    """Exclude artwork metadata recursively, retaining all other unknown JSON fields."""
    if isinstance(value, dict):
        return {k: scrub(v) for k, v in value.items() if not ART.search(k)}
    if isinstance(value, list):
        return [scrub(v) for v in value]
    return value


def project(raw, fields):
    return {k: raw[k] for k in fields if k in raw}


def validate(raw):
    for key in ("id", "oracle_id", "name", "layout"):
        if not isinstance(raw.get(key), str) or not raw[key]:
            raise ValueError(f"missing/non-string {key}; no identity inferred from name or faces")
    for key in ("set", "collector_number", "lang", "released_at"):
        if raw.get(key) is not None and not isinstance(raw[key], str):
            raise ValueError(f"{key} must be a string or null")
    faces = raw.get("card_faces")
    if faces is not None and (not isinstance(faces, list) or not faces or
                              any(not isinstance(f, dict) for f in faces)):
        raise ValueError("card_faces must be a nonempty ordered object array or null")
    for obj in [raw] + (faces or []):
        for k in set(GAME_FIELDS + FACE_FIELDS) - {"cmc", "colors", "color_identity", "color_indicator", "keywords", "produced_mana"}:
            if obj.get(k) is not None and not isinstance(obj[k], str):
                raise ValueError(f"{k} must be a string or null")
        for k in ("colors", "color_identity", "color_indicator", "keywords", "produced_mana", "games"):
            if obj.get(k) is not None and (not isinstance(obj[k], list) or any(not isinstance(v, str) for v in obj[k])):
                raise ValueError(f"{k} must be a string array or null")
        if obj.get("cmc") is not None and (type(obj["cmc"]) not in (int, float) or not math.isfinite(obj["cmc"])):
            raise ValueError("cmc must be finite numeric or null")
    legal = raw.get("legalities")
    if legal is not None and (not isinstance(legal, dict) or any(v is not None and not isinstance(v, str) for v in legal.values())):
        raise ValueError("legalities must map formats to string/null statuses")


def rules(obj):
    row = {k: obj.get(k) for k in RULES if not k.endswith("_numeric")}
    if row["cmc"] is not None:
        row["cmc"] = float(row["cmc"])
    for k in ("power", "toughness"):
        v = obj.get(k)
        row[k + "_numeric"] = float(v) if isinstance(v, str) and re.fullmatch(r"[+-]?\d+(?:\.\d+)?", v) else None
        if row[k + "_numeric"] is not None and not math.isfinite(row[k + "_numeric"]):
            row[k + "_numeric"] = None
    return row


def connect():
    if duckdb.__version__ != "1.4.3":
        raise s.SnapshotError("Install pinned research requirements (DuckDB 1.4.3).")
    return duckdb.connect(config={"enable_external_access": "true", "threads": "2"})


def check_relations(db):
    for table, keys in KEYS.items():
        group = ",".join(keys)
        nulls = " OR ".join(k + " IS NULL" for k in keys)
        if db.execute(f"SELECT count(*) FROM {table} WHERE {nulls}").fetchone()[0] or db.execute(
                f"SELECT count(*) FROM (SELECT {group} FROM {table} GROUP BY {group} HAVING count(*) > 1)").fetchone()[0]:
            raise s.SnapshotError(f"Invalid or duplicate {table} key")
    for table in ("faces", "printings", "legalities"):
        if db.execute(f"SELECT count(*) FROM {table} t ANTI JOIN cards c USING(snapshot_id,oracle_id,card_version)").fetchone()[0]:
            raise s.SnapshotError(f"Orphan {table} card reference")
    if db.execute("SELECT count(*) FROM legalities l ANTI JOIN printings p USING(snapshot_id,printing_id,oracle_id,card_version)").fetchone()[0]:
        raise s.SnapshotError("Orphan legality printing reference")
    if db.execute("SELECT count(*) FROM (SELECT snapshot_id,oracle_id,card_version FROM faces GROUP BY ALL HAVING min(face_index) <> 0 OR max(face_index)+1 <> count(*))").fetchone()[0]:
        raise s.SnapshotError("Non-contiguous face order")


def attach(db, directory):
    for table in SCHEMAS:
        db.read_parquet(str(directory / (table + ".parquet"))).create_view(table)


def standard_view(db):
    # Scryfall standard is not an Arena BO1 ban list. Preserve this distinction.
    db.execute("""CREATE VIEW standard_legality AS
        SELECT l.*, p.games AS printing_games,
          CASE WHEN g.platform = 'arena' THEN 'arena_format_unspecified'
               ELSE g.platform END AS platform,
          'provider_reported_not_independently_verified' AS authority
        FROM legalities l JOIN printings p USING(snapshot_id,printing_id,oracle_id,card_version),
        UNNEST(CASE WHEN p.games IS NULL OR len(p.games)=0 THEN ['unspecified'] ELSE p.games END) g(platform)
        WHERE l.format='standard'""")


def inspect_catalog(directory):
    directory = Path(directory)
    manifest = s.strict_json((directory / "manifest.json").read_bytes())
    if manifest["schema_version"] != VERSION or manifest["normalizer"] != NORMALIZER:
        raise s.SnapshotError("Unsupported catalog version")
    expected_id = s.digest({"snapshot_id": manifest["source"]["snapshot_id"], "schema": VERSION, "normalizer": NORMALIZER})
    if manifest["catalog_id"] != expected_id or manifest["schemas"] != SCHEMAS:
        raise s.SnapshotError("Catalog identity/schema metadata mismatch")
    with connect() as db:
        attach(db, directory)
        check_relations(db)
        for table, schema in SCHEMAS.items():
            actual = {r[0]: r[1] for r in db.execute(f"DESCRIBE {table}").fetchall()}
            if actual != schema:
                raise s.SnapshotError(f"Schema mismatch: {table}")
            if db.execute(f"SELECT count(*) FROM {table} WHERE snapshot_id <> ?", [manifest["source"]["snapshot_id"]]).fetchone()[0]:
                raise s.SnapshotError(f"Snapshot identity mismatch: {table}")
            receipt = manifest["tables"][table]
            if s.file_hash(directory / (table + ".parquet")) != receipt["sha256"]:
                raise s.SnapshotError(f"Parquet integrity mismatch: {table}")
            if db.execute(f"SELECT count(*) FROM {table}").fetchone()[0] != receipt["rows"]:
                raise s.SnapshotError(f"Row-count mismatch: {table}")
        rejected = manifest["tables"]["quarantine"]["rows"]
        if manifest["status"] != ("complete_with_quarantine" if rejected else "complete"):
            raise s.SnapshotError("Quarantine status mismatch")
        if manifest["input_records"] != manifest["source"]["record_count"]:
            raise s.SnapshotError("Source count metadata mismatch")
        if manifest["input_records"] != manifest["tables"]["printings"]["rows"] + manifest["tables"]["quarantine"]["rows"]:
            raise s.SnapshotError("Source reconciliation failed")
    return manifest


def normalize(root, snapshot_id, output):
    """Publish one immutable catalog, including explicit rejected-record receipts."""
    root, output = Path(root), Path(output)
    source = s.inspect(root, snapshot_id)
    # Validate observation timestamps before producing any data.
    for k, value in (("fetched_at", source["fetched_at"]), ("updated_at", source["source"]["updated_at"])):
        if datetime.fromisoformat(value.replace("Z", "+00:00")).tzinfo is None:
            raise s.SnapshotError(f"{k} must include a timezone")
    catalog_id = s.digest({"snapshot_id": snapshot_id, "schema": VERSION, "normalizer": NORMALIZER})
    output.mkdir(parents=True, exist_ok=True)
    destination = output / catalog_id
    if destination.exists():
        return inspect_catalog(destination)
    with tempfile.TemporaryDirectory(prefix=".pending-", dir=output) as temp:
        stage = Path(temp)
        handles = {t: (stage / (t + ".jsonl")).open("wb") for t in SCHEMAS}
        hashes = {t: hashlib.sha256() for t in SCHEMAS}
        counts = dict.fromkeys(SCHEMAS, 0)
        def emit(table, row):
            full = {k: row.get(k) for k in SCHEMAS[table]}
            line = s.canonical(full) + b"\n"
            handles[table].write(line)
            hashes[table].update(line)
            counts[table] += 1
        seen_printings, seen_versions = set(), set()
        try:
            with gzip.open(root / "snapshots" / snapshot_id / "source.jsonl.gz", "rb") as stream:
                for index, line in enumerate(stream, 1):
                    raw = s.strict_json(line)
                    source_hash = s.digest(raw)
                    base = {"snapshot_id": snapshot_id}
                    try:
                        validate(raw)
                        if raw["id"] in seen_printings:
                            raise ValueError("duplicate printing id in source")
                    except ValueError as error:
                        emit("quarantine", {**base, "source_record": index, "printing_id": raw.get("id"),
                             "source_hash": source_hash, "reason": str(error)})
                        continue
                    seen_printings.add(raw["id"])
                    clean = scrub(raw)
                    game = project(clean, GAME_FIELDS)
                    if "card_faces" in clean:
                        game["card_faces"] = [project(f, FACE_FIELDS) for f in clean["card_faces"]] if clean["card_faces"] is not None else None
                    version = s.digest(game)
                    base.update(oracle_id=raw["oracle_id"], card_version=version)
                    key = (raw["oracle_id"], version)
                    if key not in seen_versions:
                        seen_versions.add(key)
                        emit("cards", {**base, **rules(clean), "layout": clean["layout"], "gameplay_json": text_json(game),
                             "source_printing_id": raw["id"], "source_record": index, "source_hash": source_hash})
                        for face_index, face in enumerate(clean.get("card_faces") or [project(clean, FACE_FIELDS)]):
                            emit("faces", {**base, **rules(face), "face_index": face_index,
                                 "raw_json": text_json(face), "content_hash": s.digest(face)})
                    emit("printings", {**base, "printing_id": raw["id"], "set_code": raw.get("set"),
                         "collector_number": raw.get("collector_number"), "lang": raw.get("lang"),
                         "released_at": raw.get("released_at"), "games": raw.get("games"),
                         "raw_json": text_json(clean), "content_hash": s.digest(clean),
                         "source_record": index, "source_hash": source_hash})
                    legalities = dict(raw.get("legalities") or {})
                    legalities.setdefault("standard", None)
                    for fmt, status in sorted(legalities.items()):
                        observation = {**base, "printing_id": raw["id"], "format": fmt,
                            "status": status if status in ("legal", "not_legal", "banned", "restricted") else "unknown",
                            "raw_status": status, "platform_scope": "provider_format_unspecified",
                            "observed_at": source["fetched_at"], "source_updated_at": source["source"]["updated_at"]}
                        emit("legalities", {**observation, "content_hash": s.digest(observation)})
        finally:
            for handle in handles.values():
                handle.close()
        if counts["printings"] + counts["quarantine"] != source["record_count"]:
            raise s.SnapshotError("Source reconciliation failed")
        with connect() as db:
            for table, schema in SCHEMAS.items():
                columns = ",".join(f'"{k}" {v}' for k, v in schema.items())
                db.execute(f"CREATE TABLE {table} ({columns})")
                if counts[table]:
                    db.read_json(str(stage / (table + ".jsonl")), columns=schema, format="newline_delimited").insert_into(table)
            check_relations(db)
            receipts = {}
            for table in SCHEMAS:
                target = stage / (table + ".parquet")
                db.sql(f"SELECT * FROM {table}").write_parquet(str(target), compression="zstd")
                receipts[table] = {"rows": counts[table], "logical_sha256": hashes[table].hexdigest(), "sha256": s.file_hash(target)}
                (stage / (table + ".jsonl")).unlink()
        manifest = {"schema_version": VERSION, "normalizer": NORMALIZER, "catalog_id": catalog_id,
                    "source": source, "input_records": source["record_count"], "tables": receipts,
                    "status": "complete_with_quarantine" if counts["quarantine"] else "complete",
                    "schemas": SCHEMAS, "keys": {k: list(v) for k, v in KEYS.items()}, "duckdb_version": duckdb.__version__}
        (stage / "manifest.json").write_bytes(s.canonical(manifest) + b"\n")
        inspect_catalog(stage)
        try:
            stage.rename(destination)
        except OSError:
            if not destination.exists():
                raise
            return inspect_catalog(destination)
    return manifest
