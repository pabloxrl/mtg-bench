"""Schedule project proofs using Lean's import scanner inside the Aeneas Lake env."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def fingerprint(paths):
    result = hashlib.sha256()
    for path in sorted(paths):
        result.update(os.fsencode(path) + b'\0')
        with path.open('rb') as stream:
            result.update(hashlib.file_digest(stream, 'sha256').digest())
    return result.hexdigest()


def products(source):
    suffixes = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
    return [p for suffix in suffixes if (p := source.with_suffix(suffix)).is_file()]


def build(root):
    proofs = root / 'proofs'
    sources = (set(proofs.glob('*.lean')) - {proofs / 'MtgSpec.lean'}) | {
        proofs / 'generated/MtgEngine.lean'}
    env = dict(os.environ, LEAN_SRC_PATH=str(proofs) + os.pathsep + os.getenv('LEAN_SRC_PATH', ''))
    jobs = max(1, min(int(os.getenv('MTG_LEAN_JOBS', '3')), os.cpu_count() or 1))
    cache = root / '.tools/lean-build.json'
    try:
        previous = json.loads(cache.read_text())
        if not isinstance(previous, dict):
            previous = {}
    except (OSError, ValueError):
        previous = {}

    def dependencies(source):
        paths = subprocess.check_output(['lean', '--src-deps', source], env=env, text=True)
        return sources.intersection(Path(s).resolve() for s in paths.splitlines())

    # Lake has rebuilt the prerequisites. Invalidate on external module, toolchain,
    # kernel, spec or driver changes. Never seed this manifest into another checkout.
    external = [Path(__file__), *products(proofs / 'generated/MtgKernel.lean')]
    for directory in os.environ['LEAN_PATH'].split(os.pathsep):
        if directory and Path(directory).resolve() != proofs:
            external.extend(p for p in Path(directory).rglob('*')
                            if p.is_file() and ('.olean' in p.suffixes or '.ir' in p.suffixes))
    version = subprocess.check_output(['lean', '--version']).decode()
    base = version + fingerprint(external)
    content = {source: fingerprint([source]) for source in sources}
    records = {}

    def save_records(complete=False):
        # A partial cache is only a collection of checked module fingerprints,
        # never evidence that the whole build or its final source check passed.
        temporary = cache.with_suffix('.tmp')
        temporary.write_text(json.dumps(records if complete else previous | records))
        temporary.replace(cache)

    def unchanged(source):
        if fingerprint([source]) != content[source]:
            raise RuntimeError(f'Proof source changed during compilation: {source}')

    def compile_one(source):
        unchanged(source)
        key = hashlib.sha256((base + content[source] + ''.join(
            records[str(dep)][0] for dep in sorted(graph[source]))).encode()).hexdigest()
        output = source.with_suffix('.olean')
        if output.is_file() and previous.get(str(source)) == [key, fingerprint(products(source))]:
            return [key, previous[str(source)][1]], False
        subprocess.run(['lean', f'--root={proofs}', '-o', output, source], check=True)
        unchanged(source)
        return [key, fingerprint(products(source))], True

    print(f'Lean scanning {len(sources)} modules with {jobs} workers', flush=True)
    compiled = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        graph = dict(zip(sorted(sources), pool.map(dependencies, sorted(sources))))
        order = TopologicalSorter(graph)
        order.prepare()
        pending = {}
        ready = []
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(pending) < jobs:
                source = ready.pop()
                pending[pool.submit(compile_one, source)] = source
            for future in wait(pending, return_when=FIRST_COMPLETED).done:
                source = pending.pop(future)
                records[str(source)], rebuilt = future.result()
                save_records()
                compiled += rebuilt
                order.done(source)
            if len(records) % 25 == 0:
                print(f'Lean checked {len(records)}/{len(sources)}', flush=True)
    if any(fingerprint([source]) != original for source, original in content.items()):
        raise RuntimeError('Proof sources changed during compilation')
    save_records(complete=True)
    print(f'Lean rebuilt {compiled}, reused {len(records) - compiled}', flush=True)


if __name__ == '__main__':
    build(Path(sys.argv[1]).resolve())
