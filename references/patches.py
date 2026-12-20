"""Compile reviewed upstream source patches outside clean pinned submodules."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile


def patched_classes(root, cache, pin, javac, classpath, engine="xmage"):
    patches = pin.get('patches', [])
    if not patches:
        return None
    if engine not in ('xmage', 'forge'):
        raise ValueError('Unknown reference source')
    target = cache / f'{engine}-patched-classes'
    target.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=f'mtg-{engine}-patch-') as temporary:
        work = Path(temporary)
        for patch in patches:
            patch_path = root / patch['path']
            if hashlib.sha256(patch_path.read_bytes()).hexdigest() != patch['sha256']:
                raise ValueError(f'Upstream patch checksum mismatch: {patch_path}')
            source = work / patch['source']
            source.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / 'third_party' / engine / patch['source'], source)
            subprocess.run(['git', 'apply', '--check', str(patch_path)], cwd=work, check=True)
            subprocess.run(['git', 'apply', str(patch_path)], cwd=work, check=True)
        subprocess.run([str(javac), '-cp', classpath, '-d', str(target),
                        *[str(work / p['source']) for p in patches]], check=True)
    return target
