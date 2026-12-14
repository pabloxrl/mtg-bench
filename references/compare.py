"""Strict trace comparison. Operational failures can never become agreement."""
import hashlib
import json
from pathlib import Path
import subprocess


class ComparisonFailure(ValueError):
    pass


def differences(left, right, path='$'):
    if type(left) is not type(right):
        return [{'field': path, 'expected': left, 'actual': right}]
    result = []
    if isinstance(left, dict):
        for key in sorted(left.keys() | right.keys()):
            if key not in left or key not in right:
                result.append({'field': f'{path}.{key}', 'expected_present': key in left,
                               'actual_present': key in right})
            else:
                result.extend(differences(left[key], right[key], f'{path}.{key}'))
    elif isinstance(left, list):
        if len(left) != len(right):
            result.append({'field': path + '.length', 'expected': len(left), 'actual': len(right)})
        for i, (a, b) in enumerate(zip(left, right)):
            result.extend(differences(a, b, f'{path}[{i}]'))
    elif left != right:
        result.append({'field': path, 'expected': left, 'actual': right})
    return result


def compare(scenario, traces, identities):
    if set(traces) != {'mtg-bench', 'xmage', 'forge'} or set(identities) != set(traces):
        raise ComparisonFailure('All three engines and identities are required')
    expected = scenario['checkpoints']
    if len(expected) != len(scenario['actions']) + 1:
        raise ComparisonFailure('Scenario checkpoint count does not cover its actions')
    for engine, trace in traces.items():
        if trace.get('status') != 'complete':
            raise ComparisonFailure(f'{engine}: incomplete/unsupported/error trace: {trace.get("status")}')
        if len(trace.get('checkpoints', [])) != len(expected):
            raise ComparisonFailure(f'{engine}: truncated or extra checkpoints')
        if trace['checkpoints'][-1].get('outcome') is None:
            raise ComparisonFailure(f'{engine}: missing terminal outcome')
    for checkpoint, state in enumerate(expected):
        for engine, trace in traces.items():
            diff = differences(state, trace['checkpoints'][checkpoint])
            if diff:
                return {'status': 'diverged', 'scenario': scenario['name'],
                        'checkpoint': checkpoint, 'engine': engine,
                        'action_prefix': scenario['actions'][:checkpoint],
                        'differences': diff, 'identities': identities}
    return {'status': 'matched', 'scenario': scenario['name'], 'checkpoints': len(expected),
            'outcome': expected[-1]['outcome'], 'identities': identities}


def execute(command, scenario_path, artifact_dir, engine, timeout=120):
    """Retain stdout/stderr even on errors. Engine output is JSON, never shell code."""
    artifact_dir = Path(artifact_dir)
    artifact_dir.mkdir(parents=True, exist_ok=True)
    stdout = artifact_dir / f'{engine}.stdout.json'
    stderr = artifact_dir / f'{engine}.stderr.txt'
    try:
        with stdout.open('wb') as out, stderr.open('wb') as err:
            result = subprocess.run([*command, str(scenario_path)], stdout=out, stderr=err,
                                    timeout=timeout, check=False)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise ComparisonFailure(f'{engine}: invocation failed: {error}; artifacts: {artifact_dir}') from error
    if result.returncode:
        raise ComparisonFailure(f'{engine}: exit {result.returncode}; stderr: {stderr}')
    try:
        return json.loads(stdout.read_text())
    except (ValueError, UnicodeError) as error:
        raise ComparisonFailure(f'{engine}: malformed output: {stdout}') from error


def source_identity(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
