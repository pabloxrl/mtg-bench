"""Offline scheduler tests. Never call a model or the real compiler."""
from pathlib import Path
import tempfile
import threading
import unittest
from unittest.mock import patch
from scripts.proof_team import compiled as c


class WorkerTests(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root=Path(tmp.name).resolve()
        self.spec=dict(goals=['theorem a : True','theorem b : True'],imports=['Base'])
        self.work=self.root/'owner'
        self.src=self.work/'proofs'
        self.src.mkdir(parents=True)
        for name,source in [('Base','import Helper'),('Helper','def n := 0')]:
            (self.src/(name+'.lean')).write_text(source)
            (self.src/(name+'.olean')).write_text(name)

    def test_freeze_imports(self):
        private=self.root/'deps'
        key=c.snapshot(self.work,['Base'],private)
        (self.src/'Helper.olean').write_text('updated')
        self.assertNotEqual(c.snapshot(self.work,['Base']),key)
        self.assertEqual((private/'Helper.olean').read_text(),'Helper')

    def test_refuse_indirect_product(self):
        p=self.src/'Helper.olean'
        p.unlink()
        p.symlink_to(self.src/'Base.olean')
        with self.assertRaises(ValueError):
            c.snapshot(self.work,['Base'])

    def test_repair(self):
        def check(folder,deps,source):
            if folder.name=='1':
                return 1, 'bad proof'
            self.assertIn('  constructor\n  trivial',source)
            return 0,"'ProofSubmission.a' depends on axioms: [propext, Quot.sound]"
        def call(label,prompt):
            if label=='first1':
                return 'exact wrong'
            self.assertIn('bad proof',prompt)
            return '  constructor\n  trivial'
        result=c.worker(self.root,'first','a',self.spec['goals'][0],'','',None,call,check)
        self.assertTrue(result)
        self.assertIn('theorem a : True := by',result)

    def test_reject_forged_or_untrusted(self):
        for result in ('sorryAx','otherAxiom','Lean.ofReduceBool'):
            self.assertFalse(c.accepted('a',0,f"'ProofSubmission.a' depends on axioms: [{result}]"))
        self.assertFalse(c.accepted('a',1,"'ProofSubmission.a' does not depend on any axioms"))
        self.assertFalse(c.accepted('b',0,"'ProofSubmission.a' does not depend on any axioms"))
        self.assertTrue(c.accepted('a',0,"'ProofSubmission.a' does not depend on any axioms"))

    def test_reject_holes_before_compile(self):
        calls=[]
        result=c.worker(self.root,'first','a',self.spec['goals'][0],'','',None,
            lambda label,prompt:calls.append(label) or 'sorry',lambda *_:self.fail())
        self.assertIsNone(result)
        self.assertEqual(len(calls),3)

    def test_invalid_request(self):
        for spec in (dict(self.spec,imports=['../Bad']),dict(self.spec,goals=['theorem a : True']*2),
                     dict(self.spec,goals=['theorem a : True := by sorry','theorem b : False'])):
            with self.assertRaises(ValueError):
                c.validate(spec)

    def pair(self,critic):
        barrier=threading.Barrier(2,timeout=3)
        def local(root,label,name,statement,header,context,frozen,call):
            self.assertEqual((frozen/'Helper.olean').read_text(),'Helper')
            barrier.wait()
            return 'proof-'+name
        with patch.object(c,'worker',side_effect=local):
            return c.run(self.root,self.work,self.spec,'',critic,lambda:True)

    def test_independent_verdict(self):
        state,body=self.pair(lambda *_:'{"accept":["a"],"reason":"b needs repair"}')
        self.assertEqual(state,'review')
        self.assertIn('proof-a',body)
        self.assertNotIn('proof-b',body)

    def test_reject_changed_dependencies(self):
        with patch.object(c,'worker',side_effect=lambda *_:(self.src/'Helper.lean').write_text('new')):
            state,_=c.run(self.root,self.work,self.spec,'',lambda *_:self.fail(),lambda:True)
        self.assertEqual(state,'stale')

    def test_critic_cannot_promote_unknown(self):
        with self.assertRaises(ValueError):
            self.pair(lambda *_:'{"accept":["c"],"reason":"unseen"}')

    def test_delivery_is_separate_and_exclusive(self):
        self.pair(lambda *_:'{"accept":["a"],"reason":"approved a"}')
        c.deliver(self.root,self.work,'round')
        folder=self.work/'proof-modules-round'
        self.assertEqual((folder/'a.lean').read_text(),'proof-a')
        self.assertFalse((folder/'b.lean').exists())
        self.assertFalse((self.src/'a.lean').exists())
        with self.assertRaises(FileExistsError):
            c.deliver(self.root,self.work,'round')
