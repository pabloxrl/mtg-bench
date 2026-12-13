"""Text-only local embeddings. Downloads are an explicit, separate operation."""
import hashlib
import importlib.metadata
import json
import math
import os
from pathlib import Path
import re
import struct
import tempfile
import time
import urllib.request

from . import catalog as c, experiments as e, snapshots as s

MODEL = {
    "repository": "sentence-transformers/all-MiniLM-L6-v2",
    "revision": "1110a243fdf4706b3f48f1d95db1a4f5529b4d41",
    "files": {"onnx/model.onnx": "6fd5d72fe4589f189f8ebc006442dbb529bb7ce38f8082112682524616046452",
              "tokenizer.json": "be50c3628f2bf5bb5e3a7f17b1f74611b2561a3a27eeab05e5aa30f411572037"},
    "dimension": 384,
    "pooling": "attention-mask mean per 256-token chunk; token-count weighted chunk mean",
    "normalization": "L2 after pooling",
    "dtype": "float32-le",
    "long_input": "all WordPiece tokens, consecutive 254-token chunks plus CLS/SEP; no truncation",
}
RUNTIME = {"numpy": "2.4.2", "onnxruntime": "1.24.4", "tokenizers": "0.22.2"}


def atomic_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        temporary = Path(out.name)
        out.write(s.canonical(value))
    try:
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def file_hash(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def model_files(root):
    directory = Path(root) / MODEL["revision"]
    for name, digest in MODEL["files"].items():
        path = directory / name
        if not path.is_file() or file_hash(path) != digest:
            raise s.SnapshotError("Missing/corrupt pinned model file; run model-download: " + name)
    return directory


def download(root):
    """Only explicitly allowlisted text tokenizer/weights; never card URLs."""
    directory = Path(root) / MODEL["revision"]
    for name, digest in MODEL["files"].items():
        target = directory / name
        if target.is_file() and file_hash(target) == digest:
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        url = f'https://huggingface.co/{MODEL["repository"]}/resolve/{MODEL["revision"]}/{name}'
        for attempt in range(4):
            temporary = None
            try:
                request = urllib.request.Request(url, headers={"User-Agent": s.USER_AGENT})
                with urllib.request.urlopen(request, timeout=60) as response, tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as out:
                    temporary = Path(out.name)
                    total = 0
                    while block := response.read(65536):
                        total += len(block)
                        if total > 100 * 1024 * 1024:
                            raise s.SnapshotError("Model file exceeds 100 MiB limit")
                        out.write(block)
                if file_hash(temporary) != digest:
                    raise s.SnapshotError("Pinned model hash mismatch: " + name)
                os.replace(temporary, target)
                break
            except OSError:
                if attempt == 3:
                    raise
                time.sleep(2 ** attempt)
            finally:
                if temporary:
                    temporary.unlink(missing_ok=True)
    model_files(root)
    return {"model": MODEL, "status": "verified-local-cache"}


def token_chunks(tokens):
    """Keep every token in order; reserve CLS/SEP within the 256-token window."""
    for start in range(0, max(1, len(tokens)), 254):
        yield [101] + tokens[start:start + 254] + [102]


class LocalModel:
    def __init__(self, root, threads=2):
        if threads < 1:
            raise s.SnapshotError("threads must be positive")
        directory = model_files(root)
        for package, version in RUNTIME.items():
            try:
                actual = importlib.metadata.version(package)
            except importlib.metadata.PackageNotFoundError as error:
                raise s.SnapshotError("Install research/model-requirements.txt for local inference") from error
            if actual != version:
                raise s.SnapshotError(f"Expected {package}=={version}, found {actual}")
        import onnxruntime as ort
        from tokenizers import Tokenizer
        self.tokenizer = Tokenizer.from_file(str(directory / "tokenizer.json"))
        self.tokenizer.no_truncation()
        self.tokenizer.no_padding()
        options = ort.SessionOptions()
        options.intra_op_num_threads = threads
        options.inter_op_num_threads = 1
        self.session = ort.InferenceSession(str(directory / "onnx/model.onnx"), options, providers=["CPUExecutionProvider"])
        self.threads = threads

    def encode(self, texts):
        import numpy as np
        # Process chunks in bounded batches; every ordered face reaches the model.
        sums = np.zeros((len(texts), 384), dtype=np.float64)
        counts = np.zeros(len(texts), dtype=np.int64)
        pending = []
        def flush():
            if not pending:
                return
            width = max(len(ids) for _, ids in pending)
            ids = np.zeros((len(pending), width), dtype=np.int64)
            mask = np.zeros_like(ids)
            for i, (_, tokens) in enumerate(pending):
                ids[i, :len(tokens)] = tokens
                mask[i, :len(tokens)] = 1
            values = self.session.run(None, {"input_ids": ids, "attention_mask": mask, "token_type_ids": np.zeros_like(ids)})[0]
            for i, (owner, tokens) in enumerate(pending):
                sums[owner] += values[i, :len(tokens)].sum(axis=0, dtype=np.float64)
                counts[owner] += len(tokens)
            pending.clear()
        for owner, text in enumerate(texts):
            tokens = self.tokenizer.encode(text, add_special_tokens=False).ids
            for chunk in token_chunks(tokens):
                pending.append((owner, chunk))
                if len(pending) == len(texts):
                    flush()
        flush()
        return [unit((row / count).tolist()) for row, count in zip(sums, counts)]


def unit(vector):
    norm = math.sqrt(sum(x * x for x in vector))
    if not norm or not math.isfinite(norm):
        raise s.SnapshotError("Cannot normalize a zero/nonfinite vector")
    return [x / norm for x in vector]


def validate_vector(vector, dimension):
    if len(vector) != dimension or not all(isinstance(x, (int, float)) and math.isfinite(x) for x in vector):
        raise s.SnapshotError("Incompatible vector dimension or nonfinite values")
    if abs(sum(x * x for x in vector) - 1) > 1e-5:
        raise s.SnapshotError("Vector must be L2 normalized")
    return vector


def baseline(record, kind):
    if kind == "lexical":
        tokens = re.findall(r"\w+|\{[^}]+\}", record["text"].lower())
    else:
        tokens = []
        for index, block in enumerate([record["structured"]] + record["faces"]):
            for key, value in block["values"].items():
                if key != "type_line":
                    tokens.append(f'{index}:{key}:{c.text_json(value)}')
            tokens += [f'{index}:type:{x}' for x in re.findall(r"\w+", block["values"].get("type_line") or "")]
    vector = [0.] * 384
    for token in tokens:
        digest = hashlib.sha256(token.encode()).digest()
        vector[int.from_bytes(digest[:4], "little") % 384] += 1 if digest[4] % 2 else -1
    return unit(vector)


def spec(kind, batch_size, threads):
    if kind not in ("lexical", "structured", "text"):
        raise s.SnapshotError("Choose lexical, structured or text")
    if not 1 <= batch_size <= 256 or threads < 1:
        raise s.SnapshotError("batch-size must be 1..256 and threads must be positive")
    return {"kind": kind, "implementation": "card-vectors-v1", "dimension": 384, "dtype": "float32-le",
            "normalization": "L2", "model": MODEL if kind == "text" else {"algorithm": "signed-sha256-counts-v1", "fit": "none"},
            "runtime": RUNTIME if kind == "text" else {},
            "batch_size": batch_size, "threads": threads}


def selected(directory, standard=False, observed_date=None, exclude_name=False):
    artifact = e.features(directory, exclude_name)
    if observed_date is not None and observed_date != artifact["observed_at"][:10]:
        raise s.SnapshotError("Date must equal this archived catalog's observation date; no historical reconstruction")
    records = artifact.pop("cards")
    if standard:
        keys = {(r["oracle_id"], r["card_version"]) for r in e.query(directory, "standard")["rows"]}
        records = [r for r in records if (r["oracle_id"], r["card_version"]) in keys]
    if not records:
        raise s.SnapshotError("Selected cohort is empty")
    return artifact, records


def generate(directory, output, kind="lexical", model_cache=None, batch_size=16, threads=2,
             standard=False, observed_date=None, exclude_name=False, encoder=None):
    settings = spec(kind, batch_size, threads)
    meta, records = selected(directory, standard, observed_date, exclude_name)
    identity = {"catalog": meta, "settings": settings, "standard_paper": standard,
                "mapping": [{k: r[k] for k in ("oracle_id", "card_version", "template_hash", "input_hash")} for r in records]}
    artifact_id = s.digest(identity)
    root = Path(output)
    path = root / (artifact_id + ".json")
    if path.exists():
        load(path, directory)
        return {"artifact": str(path), "artifact_id": artifact_id, "generated": 0, "reused": len(records)}
    if kind == "text" and encoder is None:
        encoder = LocalModel(model_cache, threads).encode
    vectors, generated, reused = [], 0, 0
    for start in range(0, len(records), batch_size):
        batch = records[start:start + batch_size]
        entries, missing = [], []
        for r in batch:
            key = s.digest({"settings": settings, "input_hash": r["input_hash"]})
            cache = root / "cache" / (key + ".json")
            if cache.exists():
                entry = s.strict_json(cache.read_text())
                if entry["key"] != key or entry["hash"] != s.digest(entry["vector"]):
                    raise s.SnapshotError("Corrupt vector cache; remove the named cache file: " + str(cache))
                validate_vector(entry["vector"], 384)
                reused += 1
            else:
                entry = {"key": key, "cache": cache}
                missing.append((r, entry))
            entries.append(entry)
        computed = encoder([r["text"] for r, _ in missing]) if kind == "text" and missing else [baseline(r, kind) for r, _ in missing]
        if len(computed) != len(missing):
            raise s.SnapshotError("Model returned wrong batch row count")
        for (_, entry), vector in zip(missing, computed):
            validate_vector(vector, 384)
            vector = list(struct.unpack("<384f", struct.pack("<384f", *vector)))
            cache = entry.pop("cache")
            entry.update(vector=validate_vector(vector, 384), hash=s.digest(vector))
            atomic_json(cache, entry)
            generated += 1
        vectors.extend(entry["vector"] for entry in entries)
    result = {"artifact_id": artifact_id, **identity, "vectors": vectors, "vectors_hash": s.digest(vectors)}
    atomic_json(path, result)
    return {"artifact": str(path), "artifact_id": artifact_id, "generated": generated, "reused": reused}


def load(path, directory=None):
    value = s.strict_json(Path(path).read_text())
    identity = {k: value[k] for k in ("catalog", "settings", "standard_paper", "mapping")}
    settings = value["settings"]
    if settings != spec(settings["kind"], settings["batch_size"], settings["threads"]):
        raise s.SnapshotError("Incompatible model/settings metadata; regenerate vectors")
    if s.digest(identity) != value["artifact_id"] or s.digest(value["vectors"]) != value["vectors_hash"]:
        raise s.SnapshotError("Vector artifact checksum mismatch")
    keys = [(r["oracle_id"], r["card_version"]) for r in value["mapping"]]
    if keys != sorted(set(keys)) or len(keys) != len(value["vectors"]):
        raise s.SnapshotError("Invalid vector identity/order mapping")
    for vector in value["vectors"]:
        validate_vector(vector, settings["dimension"])
    if directory is not None:
        meta, records = selected(directory, value["standard_paper"], exclude_name=value["catalog"]["exclude_name"])
        expected = [{k: r[k] for k in ("oracle_id", "card_version", "template_hash", "input_hash")} for r in records]
        if meta != value["catalog"] or expected != value["mapping"]:
            raise s.SnapshotError("Vectors do not match this catalog and its exact representation inputs")
    return value


def cosine(a, b):
    if len(a) != len(b):
        raise s.SnapshotError("Cannot compare different vector dimensions")
    return sum(x * y for x, y in zip(a, b))


def neighbors(directory, artifact, selector, count=10, standard=False, observed_date=None):
    if count < 1:
        raise s.SnapshotError("count must be positive")
    value = load(artifact, directory)
    meta, records = selected(directory, standard, observed_date, value["catalog"]["exclude_name"])
    allowed = {(r["oracle_id"], r["card_version"]) for r in records}
    with c.connect() as db:
        c.attach(db, Path(directory))
        source = e.rows(db, "SELECT oracle_id,card_version,name,mana_cost,type_line,oracle_text,power,toughness,gameplay_json FROM cards")
    fields = {(r["oracle_id"], r["card_version"]): r for r in source}
    matches = [i for i, r in enumerate(value["mapping"]) if r["oracle_id"] == selector or fields[(r["oracle_id"], r["card_version"])]["name"] == selector]
    if len(matches) != 1:
        raise s.SnapshotError("Select one unambiguous card in the vector cohort by Oracle ID; names/revisions may be ambiguous")
    index = matches[0]
    ranked = sorted(((cosine(value["vectors"][index], v), i) for i, v in enumerate(value["vectors"])
                     if i != index and (value["mapping"][i]["oracle_id"], value["mapping"][i]["card_version"]) in allowed), key=lambda x: (-x[0], x[1]))[:count]
    result = []
    for score, i in ranked:
        row = dict(fields[(value["mapping"][i]["oracle_id"], value["mapping"][i]["card_version"])])
        row["source_fields"] = json.loads(row.pop("gameplay_json"))
        row.update(cosine=score, runtime_support="unverified_catalog_mapping", playable=False,
                   support_note="Similarity does not validate engine support; use the bridge command for a checked mapping")
        result.append(row)
    return {"artifact_id": value["artifact_id"], "observed_at": meta["observed_at"], "query": selector, "rows": result}


def compare(directory, artifacts, split_path, limit=128):
    """Fixed held-out retrieval diagnostic; no fitting or hyperparameter search."""
    if limit < 1:
        raise s.SnapshotError("evaluation limit must be positive")
    values = {}
    for path in artifacts:
        value = load(path, directory)
        kind = value["settings"]["kind"]
        if kind in values:
            raise s.SnapshotError("Duplicate baseline artifact")
        values[kind] = value
    if set(values) != {"lexical", "structured", "text"}:
        raise s.SnapshotError("Supply one lexical, structured and text artifact")
    first = values["text"]
    if any(v["mapping"] != first["mapping"] or v["catalog"] != first["catalog"] for v in values.values()):
        raise s.SnapshotError("Baseline cohorts/representations differ")
    split = s.strict_json(Path(split_path).read_text())
    expected = e.splits(directory, split["seed"], split["test_fraction"])
    if split != expected:
        raise s.SnapshotError("Split manifest does not match the catalog/identity memberships")
    train = [i for i, r in enumerate(first["mapping"]) if split["assignments"][r["oracle_id"]] == "train"]
    test = [i for i, r in enumerate(first["mapping"]) if split["assignments"][r["oracle_id"]] == "test"][:limit]
    if not train or not test:
        raise s.SnapshotError("Evaluation requires nonempty train and test cohorts")
    _, records = selected(directory, first["standard_paper"], exclude_name=first["catalog"]["exclude_name"])
    labels = [set(re.findall(r"\w+", r["structured"]["values"].get("type_line") or "")) & {"Creature", "Instant", "Sorcery", "Artifact", "Enchantment", "Land", "Planeswalker", "Battle"} for r in records]
    # DuckDB computes exact dot products without an optional numerical dependency.
    metrics = {}
    with c.connect() as db:
        db.execute("CREATE TABLE vectors (idx INTEGER, kind VARCHAR, vector FLOAT[384])")
        for kind, v in values.items():
            indices = train + test
            # Transfer bounded JSON batches: scalar Python bindings repeatedly
            # probe optional array modules for every float in the matrix.
            for start in range(0, len(indices), 256):
                batch = [{"idx": i, "vector": v["vectors"][i]} for i in indices[start:start + 256]]
                db.execute("INSERT INTO vectors SELECT (value->>'idx')::INTEGER, ?, (value->'vector')::FLOAT[384] FROM json_each(?)",
                           [kind, json.dumps(batch)])
        db.execute("CREATE TABLE training AS SELECT value::INTEGER idx FROM json_each(?)", [json.dumps(train)])
        for kind in ("lexical", "structured", "text", "combined"):
            scores = []
            for i in test:
                if kind == "combined":
                    query = """SELECT b.idx,avg(array_inner_product(a.vector,b.vector)) score FROM vectors a JOIN vectors b ON a.kind=b.kind JOIN training t ON b.idx=t.idx WHERE a.idx=? GROUP BY b.idx ORDER BY score DESC,b.idx LIMIT 1"""
                    best = db.execute(query, [i]).fetchone()[0]
                else:
                    best = db.execute("SELECT b.idx FROM vectors a JOIN vectors b ON a.kind=b.kind JOIN training t ON b.idx=t.idx WHERE a.idx=? AND a.kind=? ORDER BY array_inner_product(a.vector,b.vector) DESC,b.idx LIMIT 1", [i, kind]).fetchone()[0]
                scores.append(bool(labels[i] & labels[best]))
            metrics[kind] = {"top1_type_overlap": sum(scores) / len(scores), "queries": len(scores)}
    return {"split_manifest_hash": split["manifest_hash"], "artifact_ids": {k: v["artifact_id"] for k, v in values.items()},
            "train_revisions": len(train), "test_revisions": len(test), "test_limit": limit,
            "metric": "top-1 held-out query vs train identity broad card-type overlap; type is present in inputs, descriptive sanity diagnostic only",
            "combination": "equal mean of three cosine scores; fixed before evaluation",
            "limitations": "No relevance ground truth, tuning, synergy, strength or optimal-play claim; first sorted test revisions only; functional equivalents may cross identities",
            "results": metrics}
