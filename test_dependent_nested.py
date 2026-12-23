"""Construct a dependent function field and exercise both recursors."""
from io import BytesIO
import unittest

from sprigpi import decide
from test_nested_function import family, constant
from test_recursor import Block, bind, pi, lam, app, translate


def tree(mode="", *, reverse=False, inner=False, free=False):
    b = Block("Garden")
    e = b.e
    e.fam = {}
    family(e, "Shade", [("light", []), ("dark", [])])
    family(e, "Trail", [("end", []), ("push", ["a", "self"])], poly=True)
    d = constant(e, "Shade")
    light, dark = (constant(e, "Shade." + col) for col in ("light", "dark"))
    trail, end, push = (constant(e, title, 0) for title in ("Trail", "Trail.end", "Trail.push"))
    ty = e.const(b.name)
    container = app(trail, ty)
    P = e.name("Access")
    e.rows.append(dict(axiom=dict(name=P, type=e.pi(d, e.type), levelParams=[], isUnsafe=False)))
    def access(x):
        a = app(e.const(P), x)
        return pi("p", a, a) if inner else a

    fn = pi("key", access("x"), container)
    fields = [("x", d), ("f", fn)]
    b.spec.update(numNested=1, isRec=True, type=e.type)
    make = e.const(b.constructor("plant", [], fields, ty))
    names = [b.rec_name, b.child("rec_1")]
    prefix = [
        ("M", pi("r", ty, b.out)),
        ("N", pi("r", container, b.out)),
        ("plant", bind(fields + [("ih", pi("k", access("x"), app("N", app("f", "k"))))],
                       app("M", app(make, "x", "f")))),
        ("stop", app("N", app(end, ty))),
        ("step", bind([("y", ty), ("z", container), ("a", app("M", "y")), ("b", app("N", "z"))],
                      app("N", app(push, ty, "y", "z"))))]
    args = [x for x, _ in prefix]

    def visit(i, x):
        return app(e.const(names[i], b.w), *args, x)

    def rule(c, slots, term):
        return dict(ctor=c, nfields=len(slots), rhs=translate(e, bind(prefix + slots, term, lam)))

    child = lam("k", access(light if mode == "capture" else "x"),
                visit(0 if mode == "swap" else 1, app("f", "k")))
    rules = [
        [rule(b.ctors[0]["name"], fields, app("plant", "x", "f", child))],
        [rule(e.fam["Trail.end"], [], "stop"),
         rule(e.fam["Trail.push"], [("y", ty), ("z", container)],
              app("step", "y", "z", visit(0, "y"), visit(1, "z")))]]
    recs = []
    for i, domain in enumerate([ty, container]):
        annotation = bind(prefix + [("q", domain)], app(["M", "N"][i], "q"))
        recs.append(dict(b.rec, name=names[i], numMotives=2, numMinors=3, rules=rules[i],
                         type=translate(e, annotation)))
    if mode == "arity":
        rules[0][0]["nfields"] = 1
    if mode == "missing":
        rules[1].pop()
    if mode == "motive":
        recs[1]["numMotives"] = 1
    if mode == "order":
        rules[1].reverse()
    e.rows.append(dict(inductive=dict(types=[b.spec], ctors=b.ctors, recs=recs[::-1] if reverse else recs)))
    if mode and mode != "wrong":
        return e.bytes()

    # The argument supplied to the induction hypothesis depends on x.
    key = e.name("keyFor")
    e.rows.append(dict(axiom=dict(name=key, type=translate(e, pi("x", d, access("x"))),
                                  levelParams=[], isUnsafe=False)))
    result = "ambient" if free else light
    cases = [
        lam("q", ty, d), lam("q", container, d),
        bind(fields + [("ih", pi("k", access("x"), d))], app("ih", app(e.const(key), "x")), lam),
        result, bind([("y", ty), ("z", container), ("a", d), ("b", d)], "a", lam)]
    leaf = app(make, dark, lam("k", access(dark), app(end, ty)))
    shade = "ambient" if free else light
    branch = app(make, shade, lam("k", access(shade), app(push, ty, leaf, app(end, ty))))
    actual = app(e.const(names[0], e.one), *cases, branch)
    slots = ([("ambient", d)] if free else []) + [("w", app(e.const(P), actual))]
    e.decl("check", translate(e, bind(slots, app(e.const(P), dark if mode == "wrong" else result))),
           translate(e, bind(slots, "w", lam)))
    return e.bytes()


class DependentNested(unittest.TestCase):
    def test_checked_reductions(self):
        for reverse in (False, True):
            for inner in (False, True):
                for free in (False, True):
                    code, why = decide(BytesIO(tree(reverse=reverse, inner=inner, free=free)))
                    self.assertEqual(code, 0, why)

    def test_corrupt_rules(self):
        for mode in ("swap", "capture", "order", "arity", "missing", "motive"):
            for inner in (False, True):
                self.assertNotEqual(decide(BytesIO(tree(mode, inner=inner)))[0], 0, mode)

    def test_bad_result(self):
        for free in (False, True):
            self.assertEqual(decide(BytesIO(tree("wrong", free=free)))[0], 1)
