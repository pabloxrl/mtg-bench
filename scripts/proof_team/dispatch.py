"""Read-only proof workers. Only the integrator takes proposals into the checkout."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

def dispatch(folder):
    source = Path(__file__).with_name('Challenge.lean').read_text()
    spec = '\n\n'.join(part.split(' := by')[0] for part in source.split('\n\n'))
    def task(name):
        prompt = ('Review these Lean statements for vacuity or wrong token-ID semantics. '
                  'They are local arithmetic lemmas for sequential allocation up to 240, '
                  'not whole-game reachability. Start with PASS or REJECT and explain briefly.'
                  if name == 'critic' else
                  f'Prove ONLY {name} in Lean 4.36 core without imports. Output only raw proof body '
                  'after := by, no fences, no declarations. No sorry or axioms. '
                  'List.nodup_append uses pairwise inequality. List.range\'_eq_map_range and '
                  "List.nodup_range' 1 are available. Use omega for arithmetic.")
        with (folder / (name+'.log')).open('w') as log:
            subprocess.run(['codex','exec','--ephemeral','--skip-git-repo-check',
                '--sandbox','read-only','-o',str(folder/(name+'.txt')),
                prompt+' Do not use tools.\n'+spec],cwd=folder,stdout=log,stderr=subprocess.STDOUT,
                check=True,timeout=300)
    folder = folder.resolve()
    folder.mkdir(parents=True,exist_ok=False)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(task,['critic','fresh','bounded']))

if __name__ == '__main__':
    dispatch(Path(sys.argv[1]))
