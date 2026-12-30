#!/usr/bin/env python3
"""Supervise nv-symphony and its local GitHub integration loop together."""
import argparse
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import sys
import time
import tomllib

from integrate import load_queue, pause_queue, save


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nv-symphony", type=Path, required=True, help="Path to the nv-symphony checkout")
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--issue", type=int, action="append")
    selection.add_argument("--queue", type=Path, help="Authorized dependency queue JSON")
    cache = parser.add_mutually_exclusive_group()
    cache.add_argument("--tool-cache", type=Path, help="Trusted installed extraction/Bazel tool cache")
    cache.add_argument("--reuse-tool-cache", action="store_true", help="Snapshot each worker's installed tools for integration")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    runtime = root / ".runtime"
    runtime.mkdir(exist_ok=True)
    queue = load_queue(args.queue) if args.queue else None
    if queue:
        label = tomllib.loads((root / "symphony.toml").read_text())["tracker"]["ready_label"]
        pause_queue(queue, label)
    env = os.environ.copy()
    tools = args.tool_cache.resolve() if args.tool_cache else root / ".tools"
    if tools.is_dir():
        env["MTG_BENCH_TOOL_CACHE"] = str(tools)
    env["NV_SYMPHONY_GITHUB_TOKEN"] = subprocess.check_output(["gh", "auth", "token"], text=True).strip()
    # A local process setting, never a global Git configuration change.
    count = int(env.get("GIT_CONFIG_COUNT", "0"))
    env.update({"GIT_CONFIG_COUNT": str(count + 1), f"GIT_CONFIG_KEY_{count}": "credential.https://github.com.helper",
                f"GIT_CONFIG_VALUE_{count}": "!gh auth git-credential"})
    children = []
    stopping = False
    helper = None

    def stop(signum=None, frame=None):
        nonlocal stopping
        stopping = True
        for process in children + ([helper] if helper else []):
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)

    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    try:
        worker = subprocess.Popen([sys.executable, str(args.nv_symphony.resolve() / "bin/nv-symphony"), "run", str(root)],
                                  env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True, bufsize=0)
        children.append(worker)
        selector = selectors.DefaultSelector()
        selector.register(worker.stdout, selectors.EVENT_READ)
        started = time.monotonic()
        integration = None
        with (runtime / "supervisor.log").open("ab", buffering=0) as log:
            while not stopping:
                for key, _ in selector.select(timeout=1):
                    line = key.fileobj.readline()
                    if line:
                        log.write(line)
                        sys.stdout.buffer.write(line)
                        sys.stdout.buffer.flush()
                    if line.startswith(b"Logs: ") and integration is None:
                        snapshot = Path(line.decode().strip().removeprefix("Logs: ")).parent
                        command = [sys.executable, str(root / "scripts/symphony/integrate.py"), "--snapshot", str(snapshot),
                                   "--state-dir", str(runtime / "integration" / snapshot.name)]
                        if args.tool_cache:
                            command += ["--tool-cache", str(args.tool_cache.resolve())]
                        elif args.reuse_tool_cache:
                            command += ["--reuse-tool-cache"]
                        if queue:
                            queued = runtime / "integration" / snapshot.name / "authorized-queue.json"
                            save(queued, queue)
                            command += ["--queue", str(queued)]
                        else:
                            for issue in args.issue:
                                command += ["--issue", str(issue)]
                        integration = subprocess.Popen(command, cwd=root, env=env, start_new_session=True)
                        children.append(integration)
                        # Advisory only. A helper failure must never stop the owner.
                        try:
                            manifest = json.loads((snapshot / "manifest.json").read_text())
                            issues = list(queue["issues"]) if queue else list(map(str, args.issue))
                            helper = subprocess.Popen([
                                sys.executable, str(root / "scripts/proof_team/schedule.py"),
                                str(runtime / "parallel"), manifest["workspace_root"],
                                str(manifest["engine_port"]), str(os.getpid()), *issues],
                                cwd=root, stdin=subprocess.DEVNULL, stdout=log,
                                stderr=subprocess.STDOUT, start_new_session=True)
                        except (OSError, KeyError, TypeError, ValueError) as error:
                            print(f"Advisory helpers unavailable: {error}", flush=True)
                if any(process.poll() is not None for process in children):
                    return next((process.returncode or 1 for process in children if process.poll() is not None), 1)
                if integration is None and time.monotonic() - started > 60:
                    raise RuntimeError("Symphony did not provide a snapshot within 60 seconds")
        return 0
    finally:
        stop()
        for process in children + ([helper] if helper else []):
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()


if __name__ == "__main__":
    raise SystemExit(main())
