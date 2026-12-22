"""Isolated controls for closed list replay and verified byte comparison."""
from types import SimpleNamespace as NS
from unittest import TestCase
from unittest.mock import patch
import string_literals as sl
from kernel import Budget, Pass, PassCache, _DifferentPayloads
from stream import Decline, Reject


class VerifiedPayloads(TestCase):
    def setUp(self):
        self.spec = dict(isK=True, numParams=2, numIndices=1)
        raw = NS(families={("Eq",):(self.spec,[object()])})
        self.run = Pass(raw, {("Eq",):NS(tag="family")}, Budget(), 0)
        self.nf = self.run.nf
        self.m = self.nf.make
        self.eq = self.rigid("Eq")
        self.st = self.rigid("String")
        self.ba = self.rigid("ByteArray")
        self.byte = self.rigid("UInt8")
        self.nil = self.app(self.rigid("List.nil",(0,)), self.byte)
        self.zero = self.rigid("Nat.zero")
        self.run.successor = self.rigid("Nat.succ")
        self.run.numerals = [self.zero]
        self.run.nat_type = self.rigid("Nat")
        self.proof = self.rigid("proof")
        self.run.expand_strings = True

    def rigid(self,name,us=()):
        return self.m("Rigid",tuple(name.split(".")),us)

    def app(self,head,*args):
        for arg in args:
            head = self.m("App",head,arg)
        return head

    def buf(self,ns,width=8,bound=256,tail=None):
        seq = self.nil if tail is None else tail
        num = lambda n:self.run.literal(n)[0]
        for n in reversed(ns):
            finite = self.app(self.rigid("Fin.mk"),num(bound),num(n),self.proof)
            bits = self.app(self.rigid("BitVec.ofFin"),num(width),finite)
            byte = self.app(self.rigid("UInt8.ofBitVec"),bits)
            seq = self.app(self.rigid("List.cons",(0,)),self.byte,byte,seq)
        arr = self.app(self.rigid("Array.mk",(0,)),self.byte,seq)
        return self.app(self.rigid("ByteArray.mk"),arr)

    def matches(self,x,y,kind=None,anchor=None):
        kind = self.ba if kind is None else kind
        base = x if anchor is None else anchor
        def roundtrip(run,digits):
            return self.buf(bytes.fromhex(digits)),self.ba
        with patch.object(sl, "signature") as sig, patch("byte_literals.literal",roundtrip):
            out = sl.different_payloads(self.run, self.app(self.eq,kind,x,y),
                                       self.app(self.eq,kind,base,base))
            if out:
                sig.assert_called_once_with(self.run)
            return out

    def test_changed_byte_with_both_reflexive_orientations(self):
        a,b=self.buf([0,255]),self.buf([0,254])
        self.assertTrue(self.matches(a,b))
        self.assertTrue(self.matches(a,b,anchor=b))

    def test_string_constructor(self):
        wrap=lambda v:self.app(self.rigid("String.ofByteArray"),v,self.proof)
        self.assertTrue(self.matches(wrap(self.buf([])),wrap(self.buf([0])),self.st))

    def test_identical_or_unrelated_base(self):
        a,b=self.buf([0]),self.buf([])
        self.assertFalse(self.matches(a,a))
        self.assertFalse(self.matches(a,b,anchor=self.buf([9])))

    def test_other_type_or_unknown_eq(self):
        a,b=self.buf([0]),self.buf([])
        self.assertFalse(self.matches(a,b,self.rigid("MyBuffer")))
        with patch.dict(self.spec,{"isK":False}):
            self.assertFalse(self.matches(a,b))

    def test_nonreflexive_proof(self):
        a,b,c=self.buf([0]),self.buf([]),self.buf([1])
        with patch.object(sl,"signature") as sig:
            self.assertFalse(sl.different_payloads(self.run,self.app(self.eq,self.ba,a,b),
                                                  self.app(self.eq,self.ba,a,c)))
            sig.assert_not_called()

    def test_open_data(self):
        self.assertFalse(self.matches(self.buf([]),self.m("V",0)))

    def test_incomplete_spine(self):
        for tail in (self.rigid("hole"),self.m("Deferred",self.ba,self.ba)):
            with self.assertRaises(Decline):
                self.matches(self.buf([1]),self.buf([0],tail=tail))

    def test_out_of_range_or_wrong_width(self):
        for data in (self.buf([256]),self.buf([7],width=7),self.buf([7],bound=255)):
            with self.assertRaises(Decline):
                self.matches(self.buf([1]),data)

    def test_longer_than_byte_budget(self):
        with self.assertRaises(Decline):
            self.matches(self.buf([]),self.buf([0]*257))

    def test_rebuild_failure_does_not_certify_a_difference(self):
        with patch.object(self.nf,"_equal_at",side_effect=Decline("unresolved")):
            with self.assertRaisesRegex(Decline,"unresolved"):
                self.matches(self.buf([1]),self.buf([2]))

    def test_private_scope_ends_on_failure(self):
        with patch.object(self.nf,"apply",side_effect=Decline("unknown")):
            with self.assertRaisesRegex(Decline,"unknown"):
                sl.apply_builder(self.run,self.rigid("f"),self.nil)
        self.assertIsNone(self.nf.literal_pass)

    def test_private_scope_rejects_open_or_nested_call(self):
        with self.assertRaises(Decline):
            sl.apply_builder(self.run,self.rigid("f"),self.m("V",0))
        with patch.object(self.nf,"literal_pass",self.run):
            with self.assertRaises(Decline):
                sl.apply_builder(self.run,self.rigid("f"),self.nil)

    def test_guards_preserved_after_verified_mismatch(self):
        for i in range(4):
            k,a=bool(i&1),bool(i&2)
            cache,budget=PassCache(),Budget()
            budget.pending_k,budget.pending_application=k,a
            def first(*args):
                budget.saw_closed_list=True
                budget.pending_k=budget.pending_application=True
                raise Decline("fallback")
            with patch.object(cache,"_ordinary",first),patch.object(Pass,"check",side_effect=_DifferentPayloads):
                with self.assertRaisesRegex(Reject,"different verified byte sequences"):
                    cache.checked(None,{},budget,None,NS(tag="thm",params=()),())
            self.assertEqual((budget.pending_k,budget.pending_application),(k,a))
            self.assertFalse(cache.slots)

