import gzip
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import urllib.error

from mtg_data import snapshots as s
from mtg_data.__main__ import main

FIXTURE = Path(__file__).parent / "fixtures/cards.jsonl"


class Response(io.BytesIO):
    def __init__(self, data, headers=None):
        super().__init__(data)
        self.headers = headers or {"Content-Length": str(len(data))}


class Snapshots(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.data = gzip.compress(FIXTURE.read_bytes(), mtime=0)
        self.source = {"object": "bulk_data", "type": "oracle_cards", "id": "fixture-bulk",
                       "updated_at": "2026-01-01T00:00:00Z", "compressed_size": len(self.data),
                       "jsonl_download_uri": "https://data.scryfall.io/oracle-cards/fixture.jsonl.gz",
                       "unknown_metadata": [1, 2]}
        self.calls = []
        self.sleeps = []

    def client(self, data=None):
        def open_response(request, timeout):
            self.calls.append(request)
            self.assertEqual(timeout, 60)
            return Response(self.data if data is None else data)
        return s.Client(open_response, sleep=self.sleeps.append, clock=lambda: 0)

    def test_roundtrip_unknown_fields_idempotence_force(self):
        client = self.client()
        first = s.import_source(self.root, self.source, client)
        self.assertEqual(first["record_count"], 3)
        self.assertEqual(first["sha256"], hashlib.sha256(self.data).hexdigest())
        self.assertEqual(first["source"], self.source)
        self.assertEqual(s.inspect(self.root, first["snapshot_id"]), first)
        self.assertEqual(s.import_source(self.root, self.source, client), first)
        self.assertEqual(len(self.calls), 1)
        second = s.import_source(self.root, self.source, client, force=True)
        self.assertNotEqual(first["snapshot_id"], second["snapshot_id"])
        self.assertEqual(second["sha256"], first["sha256"])
        self.assertEqual(s.inspect(self.root, first["snapshot_id"]), first)
        path = self.root / "snapshots" / first["snapshot_id"] / "source.jsonl.gz"
        self.assertEqual(gzip.decompress(path.read_bytes()), FIXTURE.read_bytes())
        self.assertEqual([r.full_url for r in self.calls], [self.source["jsonl_download_uri"]] * 2)
        self.assertIn("mtg-bench", self.calls[0].get_header("User-agent"))
        self.assertTrue(self.calls[0].get_header("Accept"))
        self.assertIn(0.1, self.sleeps)

    def test_real_upstream_fixture(self):
        data = gzip.compress((FIXTURE.parent / "upstream-cards.jsonl").read_bytes(), mtime=0)
        self.source["compressed_size"] = len(data)
        result = s.import_source(self.root, self.source, self.client(data))
        self.assertEqual(result["record_count"], 3)
        self.assertEqual(s.inspect(self.root, result["snapshot_id"]), result)

    def test_manifest_tampering(self):
        result = s.import_source(self.root, self.source, self.client())
        path = self.root / "snapshots" / result["snapshot_id"] / "manifest.json"
        result["record_count"] += 1
        path.write_text(json.dumps(result))
        with self.assertRaises(s.SnapshotError):
            s.inspect(self.root, result["snapshot_id"])

    def test_publication_failure(self):
        with patch.object(Path, "rename", side_effect=OSError("disk failure")):
            with self.assertRaises(OSError):
                s.import_source(self.root, self.source, self.client())
        self.assertEqual(list((self.root / "snapshots").iterdir()), [])

    def test_concurrent_publication_preserves_first(self):
        # Publish another complete import immediately before the outer rename.
        original = Path.rename
        winner = []
        def racing_rename(stage, destination):
            with patch.object(Path, "rename", original):
                winner.append(s.import_source(self.root, self.source, self.client()))
            return original(stage, destination)
        with patch.object(Path, "rename", racing_rename):
            result = s.import_source(self.root, self.source, self.client())
        self.assertEqual(result, winner[0])
        self.assertEqual(len(list((self.root / "snapshots").iterdir())), 1)

    def test_default_cards(self):
        self.source["type"] = "default_cards"
        self.source["jsonl_download_uri"] = "https://data.scryfall.io/default-cards/fixture.jsonl.gz"
        self.assertEqual(s.import_source(self.root, self.source, self.client())["record_count"], 3)

    def test_malformed_and_truncated_never_publish(self):
        for data in (self.data[:-5], gzip.compress(b'{broken}\n'), gzip.compress(b'[]\n'),
                     gzip.compress(b''), gzip.compress(b'{"object":"card","id":"a","x":NaN}\n'),
                     gzip.compress(b'\xff\n'), gzip.compress(b'x' * (s.MAX_RECORD + 1))):
            with self.subTest(data=data[:20]):
                self.source["compressed_size"] = len(data)
                with self.assertRaises(s.SnapshotError):
                    s.import_source(self.root, self.source, self.client(data))
                self.assertEqual(list((self.root / "snapshots").iterdir()), [])
                self.assertEqual(list(self.root.glob('.pending-*')), [])

    def test_invalid_deflate_reports_helpful_error(self):
        data = bytearray(self.data)
        data[10] = 255  # Reserved DEFLATE block type inside an otherwise valid gzip header.
        with self.assertRaisesRegex(s.SnapshotError, "Malformed/truncated"):
            s.import_source(self.root, self.source, self.client(bytes(data)))
        self.assertEqual(list((self.root / "snapshots").iterdir()), [])

    def test_size_mismatch(self):
        self.source["compressed_size"] += 1
        with self.assertRaisesRegex(s.SnapshotError, "compressed_size"):
            s.import_source(self.root, self.source, self.client())

    def test_corruption_rejected_by_inspect_and_reimport(self):
        manifest = s.import_source(self.root, self.source, self.client())
        payload = self.root / "snapshots" / manifest["snapshot_id"] / "source.jsonl.gz"
        payload.write_bytes(b'changed')
        with self.assertRaises(s.SnapshotError):
            s.inspect(self.root, manifest["snapshot_id"])
        with self.assertRaises(s.SnapshotError):
            s.import_source(self.root, self.source, self.client())

    def test_interrupted_download_and_publication(self):
        for point in ("fetch", "rename"):
            with self.subTest(point=point):
                target = patch.object(s.Client, "fetch", side_effect=KeyboardInterrupt) if point == "fetch" else patch.object(Path, "rename", side_effect=KeyboardInterrupt)
                with target, self.assertRaises(KeyboardInterrupt):
                    s.import_source(self.root, self.source, self.client())
                self.assertEqual(list((self.root / "snapshots").iterdir()), [])
                self.assertEqual(list(self.root.glob('.pending-*')), [])

    def test_retry_429_and_server_failure(self):
        responses = [urllib.error.HTTPError(s.API, 429, "limited", {"Retry-After": "2"}, None),
                     urllib.error.HTTPError(s.API, 503, "busy", {}, None), Response(self.data)]
        def opener(request, timeout):
            value = responses.pop(0)
            if isinstance(value, Exception):
                raise value
            return value
        result = s.Client(opener, self.sleeps.append, lambda: 0).fetch(s.API, self.root / "raw")
        self.assertEqual(result["attempts"], 3)
        self.assertIn(30, self.sleeps)
        self.assertEqual((self.root / "raw").read_bytes(), self.data)

    def test_retry_exhaustion_and_permanent_failure(self):
        for status, attempts in ((503, 4), (404, 1), (429, 4)):
            calls = []
            def opener(request, timeout):
                calls.append(request)
                raise urllib.error.HTTPError(s.API, status, "failed", {}, None)
            with self.assertRaises(s.SnapshotError):
                s.Client(opener, self.sleeps.append, lambda: 0).fetch(s.API, self.root / "raw")
            self.assertEqual(len(calls), attempts)

    def test_incomplete_http_restarts_file(self):
        responses = [Response(b'partial', {"Content-Length": "100"}), Response(self.data)]
        client = s.Client(lambda *a, **k: responses.pop(0), self.sleeps.append, lambda: 0)
        self.assertEqual(client.fetch(s.API, self.root / "raw")["attempts"], 2)
        self.assertEqual((self.root / "raw").read_bytes(), self.data)

    def test_long_retry_after_stops_without_shortening(self):
        def opener(*args, **kwargs):
            raise urllib.error.HTTPError(s.API, 429, "wait", {"Retry-After": "120"}, None)
        with self.assertRaises(s.SnapshotError):
            s.Client(opener, self.sleeps.append).fetch(s.API, self.root / "raw")
        self.assertEqual(self.sleeps, [])

    def test_reject_image_and_unselected_types(self):
        for url in ("https://cards.scryfall.io/image.jpg", "http://data.scryfall.io/oracle-cards/f.jsonl.gz"):
            self.source["jsonl_download_uri"] = url
            with self.assertRaises(s.SnapshotError):
                s.import_source(self.root, self.source, self.client())
        self.assertEqual(self.calls, [])
        with self.assertRaises(s.SnapshotError):
            s.inspect(self.root, "../escape")

    def test_discovery_and_cli_flow(self):
        default = dict(self.source, type="default_cards", jsonl_download_uri="https://data.scryfall.io/default-cards/f.jsonl.gz")
        data = json.dumps({"has_more": False, "data": [self.source, default, {"type": "unique_artwork"}]}).encode()
        listing = s.discover(self.client(data))
        self.assertEqual(len(listing["sources"]), 2)
        selection = self.root / "selection.json"
        with patch("mtg_data.__main__.Client", return_value=self.client(data)), patch('sys.stdout', new=io.StringIO()):
            self.assertEqual(main(["list", "--output", str(selection)]), 0)
        args = ["--store", str(self.root), "import", "--selection-file", str(selection), "--selection-id", s.source_id(self.source)]
        with patch("mtg_data.__main__.Client", return_value=self.client()), patch('sys.stdout', new=io.StringIO()):
            self.assertEqual(main(args), 0)
        snapshot = next((self.root / "snapshots").iterdir()).name
        with patch('sys.stdout', new=io.StringIO()):
            self.assertEqual(main(["--store", str(self.root), "inspect", snapshot]), 0)
        with patch('sys.stderr', new=io.StringIO()):
            self.assertEqual(main(args[:-1] + ["missing"]), 1)


if __name__ == "__main__":
    unittest.main()
