"""Portable, small evidence summaries; full traces remain in ignored artifacts."""
import hashlib
import json


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def receipt(report):
    engines = {}
    for engine, result in report['engines'].items():
        entry = {k: result[k] for k in ('status', 'winner', 'reason', 'sampled_checkpoints', 'reference_error', 'outcome_differences') if k in result}
        divergence = result.get('first_divergence')
        if divergence:
            entry['first_divergence'] = {'checkpoint': divergence['checkpoint'],
                                        'action_prefix_sha256': digest(divergence['action_prefix']),
                                        'differences': divergence['differences']}
        engines[engine] = entry
    return {'scenario': report['scenario'], 'kind': report['kind'], 'actions': report['actions'],
            'coverage': report['coverage'], 'engines': engines}
