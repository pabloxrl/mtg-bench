"""Private, bounded Lean elaboration for owner-specified theorem pairs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile
from textwrap import dedent

POLICY = Path(__file__).resolve().parents[2]
AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(r'\b(sorry\w*|admit|axiom|unsafe|partial|opaque|def|instance|example|theorem|lemma|macro|syntax|elab|run_tac|run_cmd|initialize|import|end|namespace|section|attribute|set_option|native_decide|implemented_by|extern|IO)\b|#(?:eval|print|check|reduce|run)|--|/-|\x00')
MODULE = re.compile(r'[A-Z][a-zA-Z0-9_]*')
MAX_TRIES = 3


def validate(spec):
    goals = spec.get('goals')
    imports = spec.get('imports')
    if not isinstance(imports,list) or not 1 <= len(imports) <= 6 or not all(
            isinstance(m,str) and MODULE.fullmatch(m) for m in imports):
        raise ValueError('Specify 1–6 direct imports')
    if not isinstance(goals,list) or len(goals)!=2:
        raise ValueError('Two independent goals required')
    names = []
    for statement in goals:
        if not isinstance(statement,str) or len(statement)>3000:
            raise ValueError('Invalid theorem length')
        match = re.match(r'theorem ([a-zA-Z][a-zA-Z0-9_]*)\s+',statement)
        if not match or ':' not in statement or ':=' in statement or FORBIDDEN.search(statement[8:]):
            raise ValueError('Expected theorem signature without body')
        names.append(match[1])
    if len(set(names)) != 2:
        raise ValueError('Duplicate theorem name')
    return names


def snapshot(work, imports, dest=None):
    """Fingerprint the local transitive module inputs, including compiled dependencies."""
    base = work/'proofs'
    stack = list(imports)
    seen = set()
    digest = hashlib.sha256()
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = base.joinpath(*mod.split('.'))
        for ext in ('.lean','.olean','.olean.private','.olean.server','.ir','.ir.sig'):
            item = path.with_suffix(ext)
            if not item.exists() and ext not in ('.lean','.olean'):
                continue
            if item.resolve()!=item or not item.is_file():
                raise ValueError('Missing or indirect module '+mod+ext)
            data = item.read_bytes()
            digest.update((mod+ext).encode()+b'\0'+hashlib.sha256(data).digest())
            if ext=='.lean':
                for dep in re.findall(rb'^import\s+([A-Za-z0-9_.]+)',data,re.M):
                    name = dep.decode()
                    if re.fullmatch(r'(?:generated\.)?[A-Za-z][A-Za-z0-9_]*',name) and (
                            base.joinpath(*name.split('.')).with_suffix('.lean')).exists():
                        stack.append(name)
            elif dest:
                out = dest/item.relative_to(base)
                out.parent.mkdir(exist_ok=True,parents=True)
                out.write_bytes(data)
    return digest.hexdigest()


def compiler(directory, frozen, text):
    """Only controller-pinned tools. No candidate Lake hooks, network or filesystem writes."""
    prefix = Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0'
    lake = POLICY/'.tools/aeneas/backends/lean/.lake'
    libs = [frozen, *sorted(lake.glob('packages/*/.lake/build/lib/lean')), lake/'build/lib/lean']
    binary = prefix/'bin/lean'
    path = directory/'Candidate.lean'
    path.write_text(text)
    allowed = ' '.join('(subpath '+json.dumps(str(p.resolve()))+')' for p in [prefix,*libs,directory])
    profile = ('(version 1)(deny default)(allow process-exec (literal '+json.dumps(str(binary))+'))'
               '(allow sysctl-read)(allow mach-lookup)(allow file-read-metadata)(allow file-map-executable)'
               '(allow file-read* (literal "/") (subpath "/System") (subpath "/usr/lib") (literal "/dev/null") '
               '(literal "/dev/random") (literal "/dev/urandom") '+allowed+')')
    cmd = ['/usr/bin/sandbox-exec','-p',profile,str(binary),'-j1','-T','800000','Candidate.lean']
    with (directory/'lean.log').open('w') as log:
        proc = subprocess.run(cmd,cwd=directory,env={'LEAN_PATH':os.pathsep.join(map(str,libs)),
            'LANG':'en_US.UTF-8'},stdin=subprocess.DEVNULL,stdout=log,stderr=subprocess.STDOUT,timeout=180)
    output = (directory/'lean.log').read_text(errors='replace')[:12000]
    return proc.returncode,output


def accepted(name, code, output):
    if code or 'error:' in output or 'sorry' in output:
        return False
    label = re.escape("'ProofSubmission."+name+"'")
    if re.search('^'+label+' does not depend on any axioms$',output,re.M):
        return True
    match = re.search('^'+label+r' depends on axioms: \[([^\]]*)\]$',output,re.M)
    return bool(match and set(match[1].split(', ')) <= AXIOMS)


def worker(root, label, name, statement, header, context, frozen, call, check=None):
    check = check or compiler
    folder = root/label
    folder.mkdir()
    prompt = ('Return ONLY the tactic body after := by for the last theorem. Start at column zero. '
              'No fences, declarations, comments, holes, new premises or imports. '
              'Lean 4.36, one goal. The controller will compile and return errors for repair.\n'
              +context+'\nFrozen target:\n'+header+statement+' := by\n')
    feedback = ''
    for attempt in range(1,MAX_TRIES+1):
        turn = folder/str(attempt)
        turn.mkdir()
        answer = call(label+str(attempt),prompt+feedback)
        body = re.sub(r'^\x60\x60\x60(?:lean4?)?\s*\n|\n\x60\x60\x60$', '',answer.strip('\n'))
        body = dedent(body).strip()
        if not body or FORBIDDEN.search(body):
            feedback = '\nInvalid body. Supply tactics only, without comments or declarations.'
            continue
        candidate = header+statement+' := by\n'+'\n'.join('  '+x for x in body.splitlines())+'\n'
        code,output = check(turn,frozen,candidate+'#print axioms '+name+'\nend ProofSubmission\n')
        if accepted(name,code,output):
            result = candidate+'end ProofSubmission\n'
            (folder/'checked.lean').write_text(result)
            return result
        feedback = '\nRepair this previous attempt:\n'+body+'\nLean diagnostics:\n'+output[:3800]
    return None


def run(folder, work, spec, context, call, current, *, workers=2):
    names = validate(spec)
    imports = spec['imports']
    header = ''.join('import '+m+'\n' for m in imports)+(
        '\nopen Aeneas Aeneas.Std mtg_engine\nnamespace ProofSubmission\n')
    with tempfile.TemporaryDirectory(dir=folder) as temp:
        frozen = Path(temp)/'modules'
        revision = snapshot(work,imports,frozen)
        (folder/'dependencies.sha256').write_text(revision)
        if not current():
            return 'stale','Inputs changed during snapshot.'
        with ThreadPoolExecutor(max_workers=workers) as pool:
            jobs = [pool.submit(worker,folder,label,name,statement,header,context,frozen,call)
                    for label,name,statement in zip(('first','second'),names,spec['goals'])]
            results = []
            for name,job in zip(names,jobs):
                try:
                    results.append(job.result())
                except (ValueError,OSError,subprocess.SubprocessError) as exc:
                    (folder/(name+'.error')).write_text(str(exc))
                    results.append(None)
    if not current() or snapshot(work,imports)!=revision:
        return 'stale','Module dependencies changed. Reissue against the new revision.'
    checked = {name:text for name,text in zip(names,results) if text}
    if not checked:
        return 'failed','Neither worker returned a checked proof.'
    verdict = call('critic','Review each compiled proof independently against the frozen task. '
        'Consider vacuity and circular assumptions. Assess only local scope. Return JSON only, '
        'with keys "accept" (array of accepted theorem names) and "reason" (short plain text). '
        'Do not reproduce code.\n'+context+'\n'+json.dumps(checked))
    review = json.loads(verdict)
    if (not isinstance(review,dict) or not isinstance(review.get('accept'),list)
        or not all(isinstance(n,str) and n in checked for n in review['accept'])
        or not isinstance(review.get('reason'),str)):
        raise ValueError('Malformed independent verdict')
    keep = [n for n in checked if n in review['accept']]
    body = (f'Compiled {len(checked)}/2. Reviewed and accepted {len(keep)}/2. '
            f'Dependency SHA256 {revision}\n'+review['reason']+'\n')
    if keep:
        (folder/'approved').mkdir()
    for n in keep:
        (folder/'approved'/(n+'.lean')).write_text(checked[n])
        body += '\n## '+n+'\n\n'+chr(96)*3+'lean\n'+checked[n]+chr(96)*3+'\n'
    return ('review' if keep else 'rejected'),body


def deliver(folder, evidence, label):
    """Offer complete modules outside the build tree. Never modify production proofs."""
    dest = evidence/('proof-modules-'+label)
    dest.mkdir(mode=0o700)
    for module in (folder/'approved').glob('*.lean'):
        with (dest/module.name).open('xb') as out:
            out.write(module.read_bytes())
