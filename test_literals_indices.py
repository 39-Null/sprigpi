"""Hand-built positive and negative controls for 0.3."""
from io import BytesIO
import unittest
from test_recursor import Block, bind, translate, app, lam, pi
from test_families import install
from test_sprigpi import Example
from sprigpi import decide
from stream import Reader, Decline
from recursor import Graph


def numbers(first="zero", second="succ"):
    b = Block("Nat")
    e = b.e
    b.spec.update(type=e.type, isRec=True)
    t = e.const(b.name)
    z = e.const(b.constructor(first, [], [], t))
    s = e.const(b.constructor(second, [], [("x", t)], t))
    step = bind([("x", t), ("ih", app("m", "x"))], app("m", app(s, "x")))
    prefix = [("m", pi("x", t, b.out)), ("z", app("m", z)), ("s", step)]
    b.rec["type"] = translate(e, bind(prefix + [("x", t)], app("m", "x")))
    rec = app(e.const(b.rec_name, b.w), "m", "z", "s")
    b.rule(0, bind(prefix, "z", lam))
    b.rule(1, bind(prefix + [("x", t)], app("s", "x", app(rec, "x")), lam))
    return b, t, z, s


def indexed(wrong=False):
    # Ladder : Prop -> Type. A child at P can build a parent at (P -> P).
    b = Block("Ladder")
    e = b.e
    b.spec.update(type=e.pi(e.prop, e.type), isRec=True, numIndices=1)
    b.rec.update(numIndices=1)
    t = e.const(b.name)
    base = [("p", e.prop)]
    fields = base + [("tail", app(t, "p"))]
    new = pi("a", "p", "p")
    leaf = e.const(b.constructor("leaf", [], base, app(t, "p")))
    up = e.const(b.constructor("up", [], fields, app(t, new)))
    major = base + [("obj", app(t, "p"))]
    trivial = bind(base, app("m", "p", app(leaf, "p")))
    step = bind(fields + [("ih", app("m", "p", "tail"))], app("m", new, app(up, "p", "tail")))
    prefix = [("m", bind(major, b.out)), ("z", trivial), ("s", step)]
    b.rec["type"] = translate(e, bind(prefix + major, app("m", "p", "obj")))
    rec = app(e.const(b.rec_name, b.w), "m", "z", "s")
    b.rule(0, bind(prefix + base, app("z", "p"), lam))
    ih = app(rec, new if wrong else "p", "tail")
    b.rule(1, bind(prefix + fields, app("s", "p", "tail", ih), lam))
    return b, t, leaf, up


class Regression(unittest.TestCase):
    def check(self, e, expected):
        exit_code, message = decide(BytesIO(e.bytes()))
        self.assertEqual(exit_code, expected, message)

    def test_structural_numerals(self):
        for i in (0, 1, 7, 21, 512):
            b, t, z, s = numbers()
            e = install(b)
            k = e.expr("natVal", str(i))
            e.decl("number", t, k)
            self.check(e, 0)

    def test_literal_recursion(self):
        b, t, z, s = numbers()
        e = install(b)
        for number in (0, 1, 2, 5, 10):
            arg = e.expr("natVal", str(number))
            # The recursor chooses Prop at zero and Nat at any successor.
            motive = lam("n", t, e.type)
            step = lam("n", t, lam("ih", e.type, t))
            annot = translate(e, app(e.const(b.rec_name, e.level("succ", e.one)),
                                     motive, e.prop, step, arg))
            e.decl("chosen"+str(number), annot, z if number else e.pi(e.prop, e.x))
            self.check(e, 0)
        e.decl("bad", annot, e.prop)
        self.check(e, 1)

    def test_forged_constructors(self):
        for first, second in (("succ", "zero"), ("start", "next")):
            b, t, z, s = numbers(first, second)
            e = install(b)
            self.check(e, 0)
            e.decl("bad", t, e.expr("natVal", "0"))
            self.check(e, 1)

    def test_nat_axiom(self):
        e = Example()
        n = e.name("Nat")
        e.rows.append(dict(axiom=dict(name=n, levelParams=[], type=e.type, isUnsafe=False)))
        e.decl("x", e.const(n), e.expr("natVal", "0"))
        self.check(e, 1)

    def test_noncanonical(self):
        for x in ("", "-1", "00", "1 ", True, 1, "２", "\n", [], None):
            with self.assertRaises(Decline):
                Reader().expr("natVal", x)

    def test_decimal_cost_bound(self):
        b, t, z, s = numbers()
        e = install(b)
        huge = e.expr("natVal", "3" * 20000)
        self.check(e, 0)
        e.decl("huge", t, huge)
        self.check(e, 2)

    def test_bad_recursive_index(self):
        b, *_ = indexed(True)
        self.check(install(b), 2)

    def test_indexed_reduction(self):
        b, t, leaf, up = indexed()
        e = install(b)
        self.check(e, 0)
        # Reconstruct a chain of two steps with three distinct indices.
        p = pi("P", e.prop, "P")
        q = pi("x", p, p)
        r = pi("y", q, q)
        x = app(up, q, app(up, p, app(leaf, p)))
        motive = bind([("p", e.prop), ("obj", app(t, "p"))], e.type, lam)
        start = lam("p", e.prop, e.prop)
        step = bind([("p", e.prop), ("obj", app(t, "p")), ("ih", e.type)], "ih", lam)
        annot = translate(e, app(e.const(b.rec_name, e.level("succ", e.one)),
                                 motive, start, step, r, x))
        e.decl("chain", annot, translate(e, p))
        self.check(e, 0)

    def test_alias_requires_matching_universe_and_validation(self):
        raw = Reader()
        raw.levels.append(("succ", 0))
        name = ("wrapper",)
        raw.exprs.extend([("const", name, (1,)), ("sort", 0), ("app", 0, 1),
                          ("const", name, (0,)), ("app", 3, 1)])
        g = Graph(raw, ("F",))
        self.assertNotEqual(g.read(2, ()), g.read(1, ()))
        raw.sort_identities.add(name)
        g = Graph(raw, ("F",))
        self.assertEqual(g.read(2, ()), g.read(1, ()))
        self.assertNotEqual(g.read(4, ()), g.read(1, ()))


if __name__ == "__main__":
    unittest.main()
