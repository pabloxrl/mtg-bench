"""Negative controls. No mutation ever touches the live source or release build."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from check import check

def reject_drift(root, tmp):
    text = (root/'proofs/TokenIdentity.lean').read_text()
    check(root/'proofs/TokenIdentity.lean')
    original = 'theorem fresh (old'
    if text.count(original) != 1:
        raise ValueError('Review theorem mutation site')
    mutant = tmp/'Weak.lean'
    mutant.write_text(text.replace(original,'theorem fresh (_impossible : False) (old'))
    try:
        check(mutant, negative_control=True)
    except subprocess.CalledProcessError as e:
        if Path(e.cmd[0]).name != 'lake' or e.returncode != 1:
            raise
        if "theorem statement do not match: 'TokenIdentity.fresh'" not in (e.stdout + e.stderr):
            raise RuntimeError(e.stdout + e.stderr) from e
        print('Comparator rejected an impossible premise in TokenIdentity.fresh')
    else:
        raise RuntimeError('Comparator accepted changed statement')

def reject_duplicate(root, tmp):
    for name in ['Cargo.toml','Cargo.lock','rust-toolchain.toml']:
        shutil.copy(root/name,tmp/name)
    shutil.copytree(root/'crates',tmp/'crates')
    cmd = ['cargo','test','--target-dir',str(tmp/'target'),'--offline','--locked','-p','mtg-engine','--lib',
           'real_token_spells_create_typed_fresh_objects']
    def test():
        return subprocess.run(cmd,cwd=tmp,capture_output=True,text=True)
    before = test()
    if before.returncode or '1 passed' not in before.stdout:
        raise RuntimeError(before.stdout+before.stderr)
    src = tmp/'crates/engine/src/spells.rs'
    code = src.read_text()
    if code.count('id: self.next_id,') != 1:
        raise ValueError('Review allocation mutation site')
    src.write_text(code.replace('id: self.next_id,', 'id: self.next_id - n as u8,'))
    result = test()
    if result.returncode != 101 or '1 failed' not in result.stdout:
        raise RuntimeError(result.stdout+result.stderr)
    if 'assertion `left == right` failed' not in result.stdout:
        raise RuntimeError(result.stdout)
    print('Token spell regression passed on original and caught duplicate IDs')

if __name__ == '__main__':
    root = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        reject_duplicate(root,Path(tmp))
        reject_drift(root,Path(tmp))
