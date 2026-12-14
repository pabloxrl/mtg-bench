"""Comparator unit tests use synthetic states, never claim live engine validation."""
from copy import deepcopy
import unittest
from references.compare import ComparisonFailure, compare, differences


class ComparisonTests(unittest.TestCase):
    def setUp(self):
        self.scenario = {'name': 'synthetic-comparator-unit-test', 'actions': [{'kind': 'Pass'}],
                         'checkpoints': [{'life': [20, 20], 'outcome': None},
                                         {'life': [20, 0], 'outcome': {'winner': 0, 'reason': 'Life'}}]}
        self.identities = {e: {'test_only': True} for e in ('mtg-bench', 'xmage', 'forge')}
        self.traces = {e: {'status': 'complete', 'checkpoints': deepcopy(self.scenario['checkpoints'])}
                       for e in self.identities}

    def test_intermediate_mutation_reports_first_divergence(self):
        self.traces['forge']['checkpoints'][0]['life'][1] = 19
        report = compare(self.scenario, self.traces, self.identities)
        self.assertEqual(report['status'], 'diverged')
        self.assertEqual(report['checkpoint'], 0)
        self.assertEqual(report['differences'][0]['field'], '$.life[1]')
        self.assertEqual(report['identities'], self.identities)
        self.assertEqual(report['action_prefix'], [])

    def test_outcome_mutation_detected(self):
        self.traces['xmage']['checkpoints'][-1]['outcome']['winner'] = 1
        report = compare(self.scenario, self.traces, self.identities)
        self.assertEqual(report['checkpoint'], 1)
        self.assertEqual(report['action_prefix'], self.scenario['actions'])

    def test_matching_unit_fixture(self):
        self.assertEqual(compare(self.scenario, self.traces, self.identities)['status'], 'matched')

    def test_truncation_and_unavailable_fail_closed(self):
        for status in ('timeout', 'unsupported', 'crash', None):
            self.traces['forge']['status'] = status
            with self.assertRaises(ComparisonFailure):
                compare(self.scenario, self.traces, self.identities)
        self.traces['forge']['status'] = 'complete'
        self.traces['forge']['checkpoints'].pop()
        with self.assertRaises(ComparisonFailure):
            compare(self.scenario, self.traces, self.identities)

    def test_missing_fields_and_types_not_coerced(self):
        self.assertTrue(differences({'tapped': False}, {'tapped': 0}))
        self.assertTrue(differences({'damage': 0}, {}))
        self.assertTrue(differences(['p0c01', 'p0c02'], ['p0c02', 'p0c01']))


if __name__ == '__main__':
    unittest.main()
