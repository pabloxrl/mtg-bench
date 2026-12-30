"""Offline checks for the advisory issue scheduler."""
import json
from pathlib import Path
import tempfile
import threading
import unittest
from unittest.mock import patch
from scripts.proof_team import schedule as s


class ParallelTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.work = self.root/'work'
        self.out = self.work/'.nv-evidence/parallel-review.md'
        self.out.parent.mkdir(parents=True)
        self.spec = self.out.parent/'acceptance.md'
        self.spec.write_text('Some independent requirements. '*25)
        self.calls = []

    def ask(self, folder, name, prompt):
        self.calls.append(name)
        return {'planner':'["prove upper bound","design replay tests"]',
                'critic':'PASS checked'}.get(name,'proposal')

    def batch(self, ask=None):
        s.batch(self.root,73,self.work,lambda:True,ask or self.ask)

    def test_limit_and_order(self):
        barrier = threading.Barrier(2,timeout=3)
        def ask(folder,name,prompt):
            if name in ('first','second'):
                barrier.wait()
            return self.ask(folder,name,prompt)
        self.batch(ask)
        self.batch()
        self.assertEqual(self.calls[0],'planner')
        self.assertEqual(self.calls[-1],'critic')
        self.assertCountEqual(self.calls,['planner','first','second','critic'])
        self.assertIn('status: review',self.out.read_text())
        self.assertEqual(s.LIMIT,2)

    def test_small(self):
        self.spec.write_text('One typo')
        self.batch()
        self.assertEqual(self.calls,[])
        self.assertIn('serial',self.out.read_text())

    def test_coupled_or_duplicate(self):
        for raw in ('[]','["one"]','["same long job", "same long job"]'):
            self.assertEqual(s.plan(73,'x'*800,lambda *_:raw),{})

    def test_active_milestones(self):
        for number in (37,38,39):
            self.assertEqual(len(s.plan(number,'',None)),2)

    def test_changed_input(self):
        def ask(folder,name,prompt):
            if name=='critic':
                self.spec.write_text('different revision')
            return self.ask(folder,name,prompt)
        self.batch(ask)
        self.assertFalse(self.out.exists())
        self.assertEqual((self.root/'GH-73/status').read_text().strip(),'stale')

    def test_failure_does_not_retry(self):
        self.batch(lambda *_:1/0)
        self.batch()
        self.assertFalse(self.out.exists())
        self.assertEqual(self.calls,[])
        self.assertTrue((self.root/'GH-73/failure.txt').is_file())

    def test_rejection(self):
        def ask(folder,name,prompt):
            return 'REJECT' if name=='critic' else self.ask(folder,name,prompt)
        self.batch(ask)
        self.assertIn('status: rejected',self.out.read_text())

    def test_wait_for_acceptance(self):
        self.spec.unlink()
        self.batch()
        self.assertFalse((self.root/'GH-73').exists())

    def test_single_scheduler(self):
        with s.exclusive(self.root/'lock'):
            with self.assertRaises(BlockingIOError):
                with s.exclusive(self.root/'lock'):
                    self.fail()

    def test_only_active_authorized_workspace(self):
        path = self.root/'GH-73'
        path.mkdir()
        row = dict(issue_id='73',session_id='live',workspace_path=str(path))
        with patch.object(s,'urlopen') as get:
            def active(allowed):
                get.return_value.__enter__.return_value.read.return_value = json.dumps({'running':[row]})
                return s.active(4347,self.root,allowed)
            self.assertIsNone(active({37}))
            self.assertEqual(active({73}),(73,path))
            row['session_id']=None
            self.assertIsNone(active({73}))
            row.update(session_id='active',workspace_path=str(self.work))
            self.assertIsNone(active({73}))


class RoundTests(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root=Path(tmp.name).resolve()
        self.work=self.root/'work'
        self.ev=self.work/'.nv-evidence'
        self.requests=self.ev/'proof-requests'
        self.requests.mkdir(parents=True)
        (self.ev/'acceptance.md').write_text('- [ ] Complete proofs. '*30)
        (self.work/'proofs').mkdir()
        self.src=self.work/'proofs/Clock.lean'
        self.src.write_text('theorem sample : True := by trivial')
        self.clock=100000
        self.resources=s.capacity.Resources(0.4,1,25)
        self.calls=[]
        self.journal=self.root/'GH-73/rounds'

    def request(self,name='a',first='prove the next round upper limit'):
        (self.requests/(name+'.json')).write_text(json.dumps(dict(
            tasks=[first,'prove the initial state satisfies the invariant'],
            files=['proofs/Clock.lean'])))

    def dispatch(self,ask=None,live=lambda:True,number=73):
        def answer(folder,name,prompt):
            self.calls.append(name)
            if ask:
                return ask(name)
            return {'critic':'PASS ok','planner':'["upper bound proof","initial state proof"]'}.get(name,'draft')
        s.followup(self.root,number,self.work,live,answer,lambda:self.clock,resources=self.resources)

    def test_restart_and_successive_batches(self):
        self.request()
        self.request('b','prove the lower bound on allocations')
        self.dispatch()
        self.dispatch()
        self.assertEqual(len(self.calls),3)
        self.clock+=301
        self.dispatch()
        self.clock+=301
        self.dispatch()
        self.assertEqual(len(self.calls),6)
        self.assertEqual(len(list(self.ev.glob('proof-result-*'))),2)
        self.request('c')
        self.dispatch()
        self.assertEqual((self.journal/'request-c/status').read_text().strip(),'duplicate')
        self.assertEqual(len(self.calls),6)

    def test_changed_module(self):
        self.request()
        def answer(name):
            if name=='critic':
                self.src.write_text('changed')
            return 'PASS draft'
        self.dispatch(answer)
        result=(self.ev/'proof-result-request-a.md').read_text()
        self.assertIn('stale',result)
        self.assertNotIn('draft',result)

    def test_reject_and_inactive(self):
        self.request()
        self.dispatch(live=lambda:False)
        self.assertFalse(self.calls)
        self.dispatch(lambda name:'REJECT missing premise' if name=='critic' else 'untrusted proposal')
        result=(self.ev/'proof-result-request-a.md').read_text()
        self.assertIn('rejected',result)
        self.assertIn('missing premise',result)
        self.assertIn('Round elapsed: 0.0 seconds',result)
        self.assertNotIn('untrusted proposal',result)

    def test_refuse_indirect_source(self):
        self.request()
        self.src.unlink()
        self.src.symlink_to(self.ev/'acceptance.md')
        self.dispatch()
        self.assertFalse(self.calls)
        self.assertTrue((self.journal/'request-a/failure.txt').exists())

    def test_no_daily_cutoff(self):
        for i in range(13):
            self.request(str(i),'prove the round bound for '+str(i))
            self.dispatch()
            self.clock+=301
        self.assertEqual(len(self.calls),39)

    def test_automatic_workpad_progress(self):
        pad=self.ev/'workpad.md'
        pad.write_text('SharedClock progress. '*40)
        self.src.rename(self.work/'proofs/SharedClock.lean')
        with patch.dict(s.TASKS,{38:('test',[])}):
            (self.work/'docs/tasks').mkdir(parents=True)
            (self.work/'docs/tasks/expansion-test.md').write_text('goal')
            self.dispatch(number=38)
            self.clock+=1801
            self.dispatch(number=38)
            self.assertEqual(len(self.calls),4)
            pad.write_text('SharedClock progress. '*41)
            self.dispatch(number=38)
            self.assertEqual(self.calls.count('planner'),2)
            self.assertEqual(self.calls.count('critic'),1)

    def test_comparator_failure_withholds_drafts(self):
        self.request()
        (self.work/'docs/tasks').mkdir(parents=True)
        (self.work/'docs/tasks/expansion-test.md').write_text('goal')
        with patch.dict(s.TASKS,{37:('test',[])}), patch.object(s,'pilot_check',side_effect=ValueError):
            self.dispatch(number=37)
        result=(self.ev/'proof-result-request-a.md').read_text()
        self.assertIn('failed',result)
        self.assertNotIn('draft',result)

    def test_change_before_critic(self):
        self.request()
        def answer(name):
            if name=='first':
                self.src.write_text('new source')
            return 'private draft'
        self.dispatch(answer)
        result=(self.ev/'proof-result-request-a.md').read_text()
        self.assertIn('stale',result)
        self.assertNotIn('private draft',result)
        self.assertNotIn('critic',self.calls)

    def test_compiled_round_publishes_only_approved_sources(self):
        spec = dict(tasks=['derive the first exact frame','derive the second exact frame'],
                    files=['proofs/Clock.lean'],imports=['Clock'],
                    goals=['theorem a : True','theorem b : True'])
        (self.requests/'compile.json').write_text(json.dumps(spec))
        (self.src.with_suffix('.olean')).write_text('frozen')
        def ask(name):
            if name=='critic':
                return '{"accept":["a"],"reason":"approved one"}'
            return '    exact True.intro'
        def check(folder,frozen,source):
            name='a' if 'theorem a ' in source else 'b'
            self.assertIn('  exact True.intro',source)
            return 0,"'ProofSubmission."+name+"' does not depend on any axioms"
        with patch.object(s.compiled,'compiler',side_effect=check) as run:
            self.dispatch(ask)
        self.assertEqual(run.call_count,2)
        out=self.ev/'proof-modules-request-compile'
        self.assertTrue((out/'a.lean').exists())
        self.assertFalse((out/'b.lean').exists())
        self.assertNotIn('theorem b',(self.ev/'proof-result-request-compile.md').read_text())

    def test_deferral_preserves_explicit_requests(self):
        self.request()
        self.request('b','prove a different initial clock invariant')
        for blocked in [(0.2,4,0),(2.6,1,1),(0.1,1,95)]:
            self.resources=s.capacity.Resources(*blocked)
            self.dispatch()
            self.assertFalse(list(self.journal.iterdir()))
            self.assertFalse(self.calls)
        self.resources=s.capacity.Resources(1.3,1,76)
        self.dispatch()
        record=json.loads((self.journal/'request-a/admission.json').read_text())
        self.assertEqual((record['pending'],record['workers']),(2,1))
        self.clock+=179
        self.dispatch()
        self.assertFalse((self.journal/'request-b').exists())
        self.resources=s.capacity.Resources(0.3,1,25)
        self.clock+=1
        self.dispatch()
        self.assertEqual(len(self.calls),6)

    def test_protect_owner_when_telemetry_missing(self):
        self.resources=s.capacity.Resources(0.2,0,None)
        self.request()
        self.dispatch()
        self.assertEqual(len(self.calls),3)
        self.assertEqual(s.capacity.decide(self.resources,0).workers,0)
        self.assertEqual(s.capacity.decide(self.resources,1).workers,1)

    def test_backlog_accelerates_and_pressure_slows(self):
        free=s.capacity.Resources(0.5,1,30)
        self.assertLess(s.capacity.decide(free,3).interval,s.capacity.decide(free,1).interval)
        self.assertEqual(s.capacity.decide(free,1).workers,2)
        for readings in [(1.2,1,10),(0.4,2,20),(0.2,1,80)]:
            self.assertEqual(s.capacity.decide(s.capacity.Resources(*readings),3).workers,1)
        limited=s.capacity.Resources(0.1,1,91)
        self.assertEqual(s.capacity.decide(limited,0).workers,0)
        self.assertEqual(s.capacity.decide(limited,1).interval,900)

    def test_usage_sources(self):
        self.assertEqual(s.capacity.percentages({'primary':{'usedPercent':46},
                          'secondary':{'used_percent':89}}),89)
        run=self.root/'runs/latest'
        run.mkdir(parents=True)
        (run/'controller.log').write_text('GH-73 rate limits updated: primary 76% / 10080m\n'
            'GH-730 rate limits updated: primary 99% used\n')
        self.assertEqual(s.capacity.dashboard_usage(self.work,73),76)
        self.assertIsNone(s.capacity.dashboard_usage(self.work,3))

    def test_transient_api_error_rechecks_session(self):
        with patch.object(s,'urlopen') as get, patch.object(s.time,'sleep'):
            response=get.return_value
            response.__enter__.return_value.read.return_value=json.dumps({'running':[]})
            get.side_effect=[TimeoutError(),response]
            self.assertIsNone(s.active(4347,self.root,{73},session=True))
            self.assertEqual(get.call_count,2)
