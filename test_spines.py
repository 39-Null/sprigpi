"""A prefix cache may skip scheduling only when no redex is possible."""
from unittest import TestCase
from unittest.mock import patch
from kernel import Budget, Pass, _drive
from levels import regions
from stream import Reader, Declaration, Reject, Decline


def private(adaptive=True):
    zero, _ = next(iter(regions(0)))
    p = Pass(Reader(), {}, Budget(None if adaptive else 400_000), zero)
    p.budget.declarations = 256
    p.nf.allow_suspension = True
    p.raw.exprs = [("sort", 0), ("const", ("H",), ()), ("bvar", 0)]
    p.raw.widths_expr = [0, 0, 1]
    p.known[("H",)] = Declaration("thm", ("H",), (), 0, None)
    return p


class ReplaySpines(TestCase):
    def test_delay_only_for_replay(self):
        p = private()
        nf = p.nf
        h = _drive(p._replay(1, ()))
        self.assertFalse(p.typed or p.constants or nf.rigid_types)
        mark = p.checkpoint()
        ty = nf._head_type(h, ())
        self.assertEqual(nf.nodes[ty], ("Sort", p.zero))
        self.assertEqual(nf.rigid_types[h], ty)
        p.rewind(mark)
        self.assertFalse(p.typed or p.constants or nf.rigid_types)
        self.assertEqual(p.infer(1, ()), (h,ty))
        self.assertIn(h, nf.rigid_types)
        for fixed, depth in ((True,256),(False,255)):
            p = private(not fixed)
            p.budget.declarations = depth
            self.assertIn(_drive(p._replay(1, ())), p.nf.rigid_types)

    def test_unbound_and_polymorphic(self):
        p = private()
        p.known.clear()
        with self.assertRaisesRegex(Reject, "undeclared constant"):
            _drive(p._replay(1, ()))
        p.known[("H",)] = Declaration("thm", ("H",), (("u",),), 0, None)
        with self.assertRaisesRegex(Reject, "wrong universe arity"):
            _drive(p._replay(1, ()))
        p.raw.levels.extend([("param", ("u",)), ("succ", 0)])
        p.raw.exprs[0] = ("sort", 1)
        p.raw.exprs[1] = ("const", ("H",), (1,))
        with self.assertRaisesRegex(Reject, "unbound universe"):
            _drive(p._replay(1, ()))
        ids = []
        for level in (p.zero, p.zero.succ()):
            h = _drive(p._replay(1, ((("u",),level),)))
            self.assertEqual(p.nf.nodes[p.nf._head_type(h, ())], ("Sort",level))
            ids.append(h)
        self.assertNotEqual(*ids)

    def test_typed_closed_only(self):
        p = private()
        n, _ = p.infer(0, ())
        with patch.object(p, "level", side_effect=AssertionError("duplicate replay")):
            self.assertEqual(_drive(p._replay(0, ())), n)
        self.assertEqual(p.nf.nodes[_drive(p._replay(2, ()))], ("V",0))
        with self.assertRaisesRegex(Reject, "free variable"):
            p.infer(2, ())

    def test_prefix_boundary(self):
        for params in range(3):
            for indices in range(3):
                nf = private().nf
                sym = ("R",)
                nf.raw.recursors[sym] = (dict(numParams=params,numIndices=indices), (1,2))
                f = nf.make("Rigid", sym, ())
                x = nf.make("V", 0)
                for width in range(params+indices+5):
                    app = nf.make("App", f, x)
                    expected = app if width < params+indices+3 else None
                    self.assertEqual(nf._known_app(f,x), expected)
                    nf.raw.mutual[sym] = (0,)
                    self.assertIsNone(nf._known_app(f,x))
                    del nf.raw.mutual[sym]
                    f = app

    def test_prune_only_unused_outer_slots(self):
        for adaptive in (True,False):
            nf = private(adaptive).nf
            a,b,c = [nf.make("Rigid", (s,), ()) for s in "ABC"]
            x,y,z = [nf.make("V", i) for i in range(3)]
            pair = nf.make("App", y,x)
            more = nf.make("App", z,pair)
            ab = nf.instantiate_many(pair,[a,b])
            before = len(nf.multi)
            self.assertEqual(nf.instantiate_many(pair,[c,a,b]), ab)
            self.assertEqual(len(nf.multi)==before, adaptive)
            self.assertEqual(nf.instantiate_many(more,[a,b]), nf.make("App",x,ab))
            self.assertEqual(nf.instantiate_many(more,[c,a,b]), nf.make("App",c,ab))
            self.assertNotEqual(nf.instantiate_many(more,[a,b]), nf.instantiate_many(more,[c,a,b]))
            with self.assertRaisesRegex(Decline,"missed dependent argument"):
                nf.instantiate_many(more,[None,a,b])

    def test_shift_distinction(self):
        nf = private().nf
        a = nf.make("Rigid", ("A",), ())
        x,y,z = [nf.make("V", i) for i in range(3)]
        ax = nf.make("App", a,x)
        expected = nf.instantiate(ax,a)
        before = len(nf.edits)
        self.assertEqual(nf.instantiate_many(ax,[a,a]), expected)
        self.assertEqual(len(nf.edits),before)
        zx = nf.make("App", z,x)
        self.assertEqual(nf.instantiate(zx,a), nf.make("App",y,a))
        self.assertEqual(nf.instantiate_many(zx,[a,a]), nf.make("App",x,a))
