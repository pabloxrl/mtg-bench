"""Stage proof bodies for human/integrator inspection. Never write into a worker."""
from pathlib import Path
import sys

def assemble(folder):
    verdict = (folder/'critic.txt').read_text().split()
    if not verdict or verdict[0] != 'PASS':
        raise ValueError('Specification review required')
    source = Path(__file__).with_name('Challenge.lean').read_text()
    for name in ('fresh', 'bounded'):
        proof = (folder/(name+'.txt')).read_text().rstrip()
        if not proof or any(line and not line.startswith('  ') for line in proof.splitlines()):
            raise ValueError(f'Expected an indented proof body for {name}')
        start = source.index(' := by\n',source.index('theorem '+name+' ')) + len(' := by\n')
        source = source[:start]+proof+source[source.index('\n\n',start):]
    with (folder/'TokenIdentity.lean').open('x') as out:
        out.write(source)

if __name__ == '__main__':
    assemble(Path(sys.argv[1]))
