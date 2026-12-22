#!/usr/bin/env python3
"""Provision independent copies of installed tools into a new worker checkout."""
import os
from pathlib import Path
import re
import tempfile

from integrate import copy_tool_cache


def provision(checkout, source):
    checkout, source = checkout.resolve(), source.resolve()
    destination = checkout / ".tools"
    if not source.is_dir():
        raise ValueError(f"Configured tool cache is missing: {source}")
    if destination == source:
        return "using this checkout's installed tools"
    if destination.is_symlink():
        raise ValueError("Refusing a symlink worker tool directory")
    names = [p.name for p in source.iterdir() if p.name == "aeneas" or re.fullmatch(r"bazel-[0-9]+\.[0-9]+\.[0-9]+-(?:darwin|linux)-(?:arm64|x86_64)(?:\.sha256)?", p.name)]
    if not names or "aeneas" not in names:
        raise ValueError("Configured cache must contain the installed Aeneas toolchain")
    required = ("src/_build/default/main.exe", "charon/charon/target/release/charon", "charon/charon/target/release/charon-driver")
    if any(not (source / "aeneas" / name).is_file() for name in required):
        raise ValueError("Configured Aeneas cache is incomplete; finish its bootstrap first")
    if (destination / "aeneas").exists() and any(not (destination / "aeneas" / name).is_file() for name in required):
        raise ValueError("Existing worker Aeneas installation is incomplete; repair it without overwriting work")
    missing = [name for name in names if not (destination / name).exists()]
    if not missing:
        return "worker tools already installed; left unchanged"
    destination.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="mtg-tools-", dir=checkout) as temporary:
        staged = Path(temporary)
        copy_tool_cache(source, staged)
        for name in ("references", "bazel-root"):
            if (staged / ".tools" / name).exists() and not (destination / name).exists():
                missing.append(name)
        for name in missing:
            target = destination / name
            if target.exists() or target.is_symlink():
                raise ValueError(f"Worker tool appeared during provisioning: {target}")
            (staged / ".tools" / name).replace(target)
    return "provisioned independent installed-tool copies"


def main():
    source = os.environ.get("MTG_BENCH_TOOL_CACHE")
    if not source:
        print("No installed-tool cache configured; see proofs/README.md for bootstrap steps")
        return
    print(provision(Path.cwd(), Path(source)))


if __name__ == "__main__":
    main()
