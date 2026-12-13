"""Immutable Scryfall bulk evidence, with bounded streaming validation."""
from __future__ import annotations

from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
import gzip
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zlib

API = "https://api.scryfall.com/bulk-data"
USER_AGENT = "mtg-bench/0.1 (research snapshots; https://github.com/pabloxrl/mtg-bench)"
TYPES = ("oracle_cards", "default_cards")
SCHEMA = 1
PARSER = "scryfall-jsonl-gzip-v1"
CHUNK = 64 * 1024
MAX_RECORD = 4 * 1024 * 1024


class SnapshotError(ValueError):
    """An actionable source or integrity failure."""


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat()


def strict_json(raw):
    def reject(value):
        raise SnapshotError(f"Non-JSON numeric constant: {value}")
    return json.loads(raw, parse_constant=reject)


def source_id(source):
    validate_source(source)
    return digest(source)


def validate_source(source):
    if not isinstance(source, dict) or source.get("type") not in TYPES:
        raise SnapshotError("Select oracle_cards or default_cards metadata from list.")
    for key in ("id", "updated_at", "jsonl_download_uri"):
        if not isinstance(source.get(key), str) or not source[key]:
            raise SnapshotError(f"Source metadata lacks {key}; run list again.")
    if type(source.get("compressed_size")) is not int or source["compressed_size"] <= 0:
        raise SnapshotError("Source compressed_size must be a positive integer.")
    url = urllib.parse.urlsplit(source["jsonl_download_uri"])
    prefix = "/" + source["type"].replace("_", "-") + "/"
    if (url.scheme != "https" or url.netloc != "data.scryfall.io" or
            not url.path.startswith(prefix) or not url.path.endswith(".jsonl.gz") or
            url.query or url.fragment):
        raise SnapshotError("Only provider bulk JSONL gzip URLs are supported; no card/image URLs.")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise SnapshotError("Unexpected source redirect; rediscover provider metadata.")


class Client:
    def __init__(self, opener=None, sleep=time.sleep, clock=time.monotonic):
        self.opener = opener or urllib.request.build_opener(NoRedirect()).open
        self.sleep, self.clock = sleep, clock
        self.last = None

    def fetch(self, url, target, limit=None):
        """Four attempts total, each restarts the unpublished file from byte zero."""
        for attempt in range(4):
            if self.last is not None:
                self.sleep(max(0, 0.1 - (self.clock() - self.last)))
            self.last = self.clock()
            request = urllib.request.Request(url, headers={
                "User-Agent": USER_AGENT, "Accept": "application/json, application/gzip;q=0.9",
                "Accept-Encoding": "identity"})
            try:
                with self.opener(request, timeout=60) as response, target.open("wb") as out:
                    if response.headers.get("Content-Encoding", "identity") != "identity":
                        raise SnapshotError("Unexpected HTTP content encoding; archive bytes must be preserved.")
                    total = 0
                    while block := response.read(CHUNK):
                        total += len(block)
                        if limit is not None and total > limit:
                            raise SnapshotError("Response exceeds advertised/allowed size.")
                        out.write(block)
                    length = response.headers.get("Content-Length")
                    if length is not None and total != int(length):
                        raise http.client.IncompleteRead(b"", int(length) - total)
                    out.flush()
                    os.fsync(out.fileno())
                return {"bytes": total, "attempts": attempt + 1,
                        "etag": response.headers.get("ETag"),
                        "last_modified": response.headers.get("Last-Modified")}
            except (urllib.error.URLError, TimeoutError, ConnectionError, http.client.HTTPException) as error:
                delay = 2 ** attempt
                if isinstance(error, urllib.error.HTTPError):
                    if error.code not in (408, 429, 500, 502, 503, 504):
                        error.close()
                        raise SnapshotError(f"HTTP {error.code}; rediscover or check provider availability.") from error
                    if error.code == 429:
                        delay = max(delay, 30)
                    retry = error.headers.get("Retry-After")
                    if retry:
                        try:
                            delay = max(delay, float(retry))
                        except ValueError:
                            delay = max(delay, (parsedate_to_datetime(retry) - datetime.now(timezone.utc)).total_seconds())
                    error.close()
                if attempt == 3 or delay > 60:
                    raise SnapshotError("Download failed; retry budget exhausted or Retry-After exceeds 60s. Try later.") from error
                self.sleep(delay)
        raise AssertionError("unreachable")


def discover(client):
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "discovery.json"
        client.fetch(API, path, limit=1024 * 1024)
        result = strict_json(path.read_bytes())
    if not isinstance(result, dict) or result.get("has_more") is not False:
        raise SnapshotError("Unexpected bulk discovery response.")
    sources = [entry for entry in result["data"] if entry.get("type") in TYPES]
    if sorted(entry["type"] for entry in sources) != sorted(TYPES):
        raise SnapshotError("Discovery must contain exactly Oracle Cards and Default Cards.")
    return {"schema_version": SCHEMA, "discovered_at": now(), "endpoint": API,
            "sources": [{"selection_id": source_id(s), "source": s} for s in sources]}


def count_records(path):
    count = 0
    try:
        with gzip.open(path, "rb") as stream:
            while line := stream.readline(MAX_RECORD + 1):
                if len(line) > MAX_RECORD:
                    raise SnapshotError("Card record exceeds 4 MiB limit.")
                card = strict_json(line.decode("utf-8"))
                if not isinstance(card, dict) or card.get("object") != "card" or not isinstance(card.get("id"), str):
                    raise SnapshotError(f"Record {count + 1} is not a Scryfall card object.")
                count += 1
    except (OSError, EOFError, UnicodeError, json.JSONDecodeError, zlib.error, RecursionError) as error:
        raise SnapshotError(f"Malformed/truncated gzip JSONL near record {count + 1}: {error}") from error
    if count == 0:
        raise SnapshotError("Empty card export.")
    return count


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def inspect(root, snapshot_id):
    if not re.fullmatch(r"[0-9a-f]{64}(?:-[0-9a-f]{32})?", snapshot_id):
        raise SnapshotError("Snapshot ID must be an immutable ID printed by import.")
    directory = root / "snapshots" / snapshot_id
    manifest = strict_json((directory / "manifest.json").read_bytes())
    payload = directory / "source.jsonl.gz"
    source = manifest["source"]
    selection = source_id(source)
    expected = digest({"selection_id": selection, "sha256": manifest["sha256"], "parser": PARSER, "schema": SCHEMA})
    if (manifest["snapshot_id"] != snapshot_id or manifest["selection_id"] != selection or
            manifest["schema_version"] != SCHEMA or manifest["parser_version"] != PARSER or
            snapshot_id.split("-")[0] != expected or
            payload.stat().st_size != manifest["bytes"] or manifest["bytes"] != source["compressed_size"] or
            file_hash(payload) != manifest["sha256"] or count_records(payload) != manifest["record_count"]):
        raise SnapshotError("Snapshot integrity check failed; preserve evidence and investigate corruption.")
    return manifest


def import_source(root, source, client, force=False):
    selection = source_id(source)
    destination = root / "snapshots"
    destination.mkdir(parents=True, exist_ok=True)
    if not force:
        for path in sorted(destination.glob("*/manifest.json")):
            existing = strict_json(path.read_bytes())
            if existing.get("selection_id") == selection:
                return inspect(root, path.parent.name)
    # Staging is on the same filesystem as publication. SIGKILL may leave an
    # ignored .pending directory, but never a visible completed snapshot.
    with tempfile.TemporaryDirectory(prefix=".pending-", dir=root) as temporary:
        stage = Path(temporary)
        payload = stage / "source.jsonl.gz"
        started = now()
        transport = client.fetch(source["jsonl_download_uri"], payload, limit=source["compressed_size"])
        if payload.stat().st_size != source["compressed_size"]:
            raise SnapshotError("Download differs from advertised compressed_size; no snapshot published.")
        count = count_records(payload)
        sha = file_hash(payload)
        identity = digest({"selection_id": selection, "sha256": sha, "parser": PARSER, "schema": SCHEMA})
        snapshot_id = identity + ("-" + uuid.uuid4().hex if force else "")
        manifest = {"schema_version": SCHEMA, "parser_version": PARSER,
                    "snapshot_id": snapshot_id, "selection_id": selection,
                    "source": source, "discovery_endpoint": API, "fetch_started_at": started,
                    "fetched_at": now(), "sha256": sha, "bytes": payload.stat().st_size,
                    "record_count": count, "transport": transport, "forced_refresh": force}
        with (stage / "manifest.json").open("wb") as out:
            out.write(canonical(manifest) + b"\n")
            out.flush()
            os.fsync(out.fileno())
        try:
            stage.rename(destination / snapshot_id)
        except OSError:
            if not (destination / snapshot_id).exists():
                raise
            return inspect(root, snapshot_id)
    return manifest
