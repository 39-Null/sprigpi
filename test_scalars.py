"""Scalar equality certificates and the earlier conversion obligations."""
import json
from types import SimpleNamespace as NS
from unittest import TestCase
from unittest.mock import patch
from kernel import Budget, Pass, PassCache, _DifferentIndices
from stream import Reject, Decline, decode_record

class Scalars(TestCase):
    def setUp(self):
        self.spec = dict(isK=True, numParams=2, numIndices=1)
        self.raw = NS(families={('Eq',): (self.spec, [object()])})
        self.run = Pass(self.raw, {('Eq',): NS(tag='family')}, Budget(), None)
        m = self.run.nf.make
        self.eq = m('Rigid', ('Eq',), ())
        self.st = m('Rigid', ('String',), ())
        self.x, self.y = m('StringLiteral', 'x'), m('StringLiteral', 'y')
        self.run.verified_strings = {self.x:b'a\0b', self.y:b'a'}
        self.goal = self.app(self.eq, self.st, self.x, self.y)
        self.proof = self.app(self.eq, self.st, self.x, self.x)

    def app(self, f, *args):
        for arg in args:
            f = self.run.nf.make('App', f, arg)
        return f

    def test_escaped_scalar(self):
        for s in ('', '\0', 'a\0b', '\0\0', 'a\x80\u07ff'):
            obj = {'ie': 10, 'strVal':s}
            self.assertEqual(decode_record(json.dumps(obj).encode()),obj)

    def test_different_verified_indices(self):
        self.assertTrue(self.run._different_indices(self.goal, self.proof))

    def test_equal_bytes_have_no_negative_certificate(self):
        self.run.verified_strings[self.y] = b'a\0b'
        self.assertFalse(self.run._different_indices(self.goal,self.proof))

    def test_unknown_terms_are_inconclusive(self):
        self.run.verified_strings.pop(self.y)
        self.assertFalse(self.run._different_indices(self.goal, self.proof))

    def test_different_left_or_non_reflexive_type(self):
        other=self.app(self.eq,self.st,self.y,self.y)
        self.assertFalse(self.run._different_indices(self.goal,other))
        self.assertFalse(self.run._different_indices(self.proof,self.goal))

    def test_incompatible_family(self):
        for key,value in [('isK', False),('numParams',1),('numIndices',0)]:
            with patch.dict(self.spec, {key:value}):
                self.assertFalse(self.run._different_indices(self.goal,self.proof))

    def test_guards_from_other_declarations_survive(self):
        for k,a in [(False,False),(True,False),(False,True),(True,True)]:
            cache, budget = PassCache(), Budget()
            budget.pending_k,budget.pending_application = k,a
            def first(*args):
                budget.pending_k = budget.pending_application = True
                budget.saw_short_string = True
                raise Decline('first')
            with patch.object(cache,'_ordinary',first),patch.object(Pass,'check',side_effect=_DifferentIndices):
                with self.assertRaisesRegex(Reject,'different verified string indices'):
                    cache.checked(None,{},budget,None,NS(tag='thm',params=()),())
            self.assertEqual((budget.pending_k,budget.pending_application),(k,a))
