"""Exercise archive recovery using real curl and a local interrupted transfer."""
import hashlib
import importlib.machinery
import importlib.util
import io
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
loader = importlib.machinery.SourceFileLoader('reference_setup', str(ROOT / 'scripts/reference-setup'))
spec = importlib.util.spec_from_loader(loader.name, loader)
setup = importlib.util.module_from_spec(spec)
loader.exec_module(setup)


class DownloadTests(unittest.TestCase):
    def test_maven_goes_online_only_for_cache_miss(self):
        with tempfile.TemporaryDirectory() as tmp:
            tool = Path(tmp) / 'fake-maven'
            tool.write_text('#!/bin/sh\necho "$1" >> calls\n'
                            'if [ "$1" = -o ]; then echo "Cannot access repo in offline mode"; exit 1; fi\n')
            tool.chmod(0o755)
            setup.download([tool], tmp, maven=True)
            self.assertEqual((Path(tmp) / 'calls').read_text().splitlines(), ['-o', '-U'])

    def test_compile_failure_is_not_retried(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(subprocess.CalledProcessError):
                setup.download([sys.executable, '-c',
                                'open("calls","a").write("x"); raise SystemExit(1)'], tmp)
            self.assertEqual((Path(tmp) / 'calls').read_text(), 'x')


class ArchiveRecoveryTests(unittest.TestCase):
    def test_interrupted_download_retries_and_checks_digest_before_extraction(self):
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode='w:gz') as archive:
            info = tarfile.TarInfo('tool/version')
            info.size = 6
            archive.addfile(info, io.BytesIO(b'pinned'))
        payload = data.getvalue()

        class Handler(BaseHTTPRequestHandler):
            attempts = 0

            def do_GET(self):
                type(self).attempts += 1
                self.send_response(200)
                self.send_header('Content-Length', str(len(payload)))
                self.end_headers()
                # Real premature EOF: curl must discard this incomplete attempt.
                self.wfile.write(payload[:10] if self.attempts == 1 else payload)
                self.close_connection = True

            def log_message(self, *args):
                pass

        server = ThreadingHTTPServer(('127.0.0.1', 0), Handler)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with tempfile.TemporaryDirectory() as temporary, patch.object(setup, 'CACHE', Path(temporary)):
                destination = Path(temporary) / 'tool'
                pin = {'url': f'http://127.0.0.1:{server.server_port}/tool.tar.gz',
                       'sha256': '0' * 64}
                with self.assertRaisesRegex(ValueError, 'Checksum mismatch'):
                    setup.archive(pin, destination)
                self.assertEqual(Handler.attempts, 2)
                self.assertFalse(destination.exists())
                self.assertEqual((Path(temporary) / 'tool.tar.gz').read_bytes(), payload)
                pin['sha256'] = hashlib.sha256(payload).hexdigest()
                setup.archive(pin, destination)
                self.assertEqual((destination / 'version').read_bytes(), b'pinned')
                self.assertEqual(Handler.attempts, 2)
        finally:
            server.shutdown()
            server.server_close()
            thread.join()


if __name__ == '__main__':
    unittest.main()
