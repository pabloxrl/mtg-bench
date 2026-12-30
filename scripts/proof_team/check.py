"""Compare fresh exports of the reviewed local specification and submitted proofs."""
import hashlib
import json
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
NAMES = ['TokenIdentity.'+n for n in ('fresh','bounded','witness')]
CONFIG = dict(challenge_module='Challenge',solution_module='Solution',
              theorem_names=NAMES,definition_names=[],
              permitted_axioms=['propext','Quot.sound','Classical.choice'])

# Lean 4.36 Lake.CLI.Check primitiveTargets and builtinTargets.
TARGETS = NAMES + CONFIG['permitted_axioms'] + """
Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk
Char optParam autoParam semiOutParam outParam
""".split()

# Reviewed bytes only. macOS lacks Linux namespaces. No candidate Lake
# configuration is loaded. Export mode still trusts the host and compiler.
PINS = {
    'Challenge.lean': '37996f3e5b7cc3023972ba04ff2f03c976e876510d05b7e7ea4de33e001fdec3',
    'Solution.lean': '1e2f765ac54e4d29eb4356e3e506f8768a0bc7e29a6fa904a7b8d60af6b10668',
}

MUTANT = '71b7d73ecbd35d25d8a6b9ebb0ce09732970de60886b17f75705f95bce03b363'

def check(solution, *, negative_control=False):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(root), ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0')
        def run(*cmd, **kw):
            return subprocess.run(cmd,cwd=root,env=env,check=True,**kw)
        prefix = Path(run('lean','--print-prefix',capture_output=True,text=True).stdout.strip())
        for module, path in [('Challenge', HERE/'Challenge.lean'),('Solution', solution)]:
            name = module+'.lean'
            data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != PINS[name]:
                if not (negative_control and module == 'Solution' and hashlib.sha256(data).hexdigest() == MUTANT):
                    raise ValueError(f'{name} differs from reviewed input')
            (root/name).write_bytes(data)
            run(prefix/'bin/lean','-o',module+'.olean',module+'.lean')
            with (root/module).open('wb') as out:
                run(prefix/'bin/leanexport',module,'--',*TARGETS,stdout=out)
        (root/'comparator.json').write_text(json.dumps(CONFIG))
        run(prefix/'bin/lake','comparator','--inadvisably-no-sandbox','--challenge-from-export','Challenge',
            '--solution-from-export','Solution',
            capture_output=negative_control,text=True)

if __name__ == '__main__':
    check(Path(sys.argv[1]))
