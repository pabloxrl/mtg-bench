"""Explicit real-model receipt generator; not part of offline verification."""
import argparse
import platform
from pathlib import Path
import resource
import sys
import time

from mtg_data import embeddings as b, experiments as e, snapshots as s


def main():
    parser = argparse.ArgumentParser(description="Explicit local-model cohort smoke; requires predownloaded model")
    parser.add_argument("catalog", type=Path)
    parser.add_argument("--output", type=Path, default=Path(".artifacts/embedding-live"))
    parser.add_argument("--model-cache", type=Path, default=Path(".artifacts/models"))
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--card", required=True, help="Unambiguous Oracle ID in selected Standard cohort")
    args = parser.parse_args()
    root = args.output
    root.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    receipt = {
        "kind": "actual-local-text-model-cohort-run", "fixture": False, "executed_at": s.now(),
        "catalog": e.provenance(args.catalog), "model": b.MODEL, "runtime": b.RUNTIME,
        "conditions": {"python": platform.python_version(), "host": platform.platform(),
                       "threads": 2, "batch_size": 16,
                       "cohort": "all archived paper Standard legal observed revisions", "names": "excluded",
                       "timing": "single local CPU run; warm OS/model file caches possible; no throughput guarantee"},
        "runs": {},
    }
    b.model_files(args.model_cache)
    paths = []
    for kind in ("lexical", "structured", "text"):
        t = time.perf_counter()
        result = b.generate(args.catalog, root, kind, args.model_cache, standard=True, exclude_name=True)
        receipt["runs"][kind] = {k: v for k, v in result.items() if k != "artifact"}
        receipt["runs"][kind]["elapsed_seconds"] = round(time.perf_counter() - t, 3)
        paths.append(result["artifact"])
        print(kind, receipt["runs"][kind], flush=True)
    b.atomic_json(root / "split.json", e.splits(args.catalog, 42))
    receipt["comparison"] = b.compare(args.catalog, paths, root / "split.json", 128)
    receipt["examples"] = {
        kind: b.neighbors(args.catalog, path, args.card, 5, True)
        for kind, path in zip(("lexical", "structured", "text"), paths)
    }
    t = time.perf_counter()
    rerun = b.generate(args.catalog, root, "text", args.model_cache, standard=True, exclude_name=True)
    receipt["cache_rerun"] = {k: v for k, v in rerun.items() if k != "artifact"}
    receipt["cache_rerun"]["elapsed_seconds"] = round(time.perf_counter() - t, 3)
    receipt["elapsed_seconds"] = round(time.perf_counter() - start, 3)
    receipt["peak_process_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    receipt["limitations"] = (
        "Type overlap is an input-visible descriptive diagnostic, not relevance ground truth, synergy or play strength. "
        "No model fitting. Catalog-runtime mapping remains unverified pending GH-14. Artifacts/weights ignored; receipt pins hashes. "
        "Ordered long inputs chunked, not sentence-transformers truncation defaults."
    )
    b.atomic_json(args.receipt, receipt)
    print(receipt["comparison"], flush=True)


if __name__ == "__main__":
    main()
