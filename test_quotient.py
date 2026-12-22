"""Synthetic quotient exports, independent of the Arena fixtures."""
import unittest
from io import BytesIO

from sprigpi import decide
from test_families import install
from test_recursor import app, bind, lam, pi, relation, translate


def signature():
    block = relation(True)
    e = install(block)
    # Give the relation a kernel equality name while preserving its
    # independently constructed recursor, including renamed parameters.
    for row in e.rows:
        if row.get("in") == block.name:
            row["str"]["str"] = "Eq"
    u, v = e.name("outer"), e.name("inner")
    U, V = e.level("param", u), e.level("param", v)
    names = {"type": e.name("Quot")}
    for key in ("mk", "lift", "ind"):
        names[key] = e.node("in", "str", dict(pre=names["type"], str=key))

    def primitive(tag, params, ty):
        n = names["mk" if tag == "ctor" else tag]
        ref = translate(e, ty)
        e.rows.append(dict(quot=dict(kind=tag, levelParams=params, name=n, type=ref)))

    pair = [("T", e.expr("sort", U)),
            ("s", pi("l", "T", pi("r", "T", e.prop)))]
    quotient = app(e.const(names["type"], U), "T", "s")
    q = e.expr("sort", e.level("max", [e.one, U]))
    primitive("type", [u], bind(pair, q))
    primitive("ctor", [u], bind(pair + [("a", "T")], quotient))
    ok = bind([("x", "T"), ("y", "T"), ("w", app("s", "x", "y"))],
              app(e.const(block.name, V), "R", app("g", "x"), app("g", "y")))
    primitive("lift", [u, v], bind(pair + [("R", e.expr("sort", V)),
              ("g", pi("i", "T", "R")), ("w", ok), ("t", quotient)], "R"))
    base = app(e.const(names["mk"], U), "T", "s", "z")
    primitive("ind", [u], bind(pair + [("P", pi("t", quotient, e.prop)),
              ("f", pi("z", "T", app("P", base))), ("q", quotient)], app("P", "q")))
    return e, names, block.name, block.ctors[0]["name"]


def check_reduction(e, names, eq, refl, *, wrong=False, delayed=False):
    # Quotient the type of propositions by equality. Lift the identity
    # into Sort 1 and compute its action at the identity proposition.
    relation = app(e.const(eq, e.one), e.prop)
    t = app(e.const(names["type"], e.one), e.prop, relation)
    rep = pi("p", e.prop, pi("h", "p", "p"))
    quotient = app(e.const(names["mk"], e.one), e.prop, relation, rep)
    f = lam("p", e.prop, "p")
    compatible = bind([("a", e.prop), ("b", e.prop),
                       ("h", app(relation, "a", "b"))], "h", lam)
    op = app(e.const(names["lift"], e.one, e.one), e.prop, relation, e.prop, f, compatible)
    if delayed:
        op = lam("q", t, app(op, "q"))
    result = app(op, quotient)
    target = pi("p", e.prop, "p") if wrong else rep
    ty = app(relation, result, target)
    proof = app(e.const(refl, e.one), e.prop, rep)
    e.decl("lift_id", translate(e, ty), translate(e, proof), tag="thm")


class QuotientChecks(unittest.TestCase):
    def verdict(self, e, wanted):
        code, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(code, wanted, msg)

    def test_alpha_renamed_primitives(self):
        self.verdict(signature()[0], 0)

    def test_lift_reduction_and_substitution(self):
        for delayed in (True, False):
            for wrong in (True, False):
                e, names, eq, refl = signature()
                check_reduction(e, names, eq, refl, delayed=delayed, wrong=wrong)
                self.verdict(e, int(wrong))

    def test_fake_prerequisite(self):
        for slot in ("type", "ctor"):
            e = signature()[0]
            for row in e.rows:
                if row.get("quot", {}).get("kind") == slot:
                    data = row.pop("quot")
                    data.pop("kind")
                    row["axiom"] = dict(data, isUnsafe=False)
            self.verdict(e, 1)

    def test_bad_signature(self):
        for slot in ("type", "ctor", "ind", "lift"):
            e = signature()[0]
            for row in e.rows:
                if row.get("quot", {}).get("kind") == slot:
                    row["quot"]["type"] = e.prop
            self.verdict(e, 1)

    def test_duplicate_primitive(self):
        e = signature()[0]
        e.rows.append(e.rows[-1])
        self.verdict(e, 1)

    def test_exchange_of_max_operands_is_undecided(self):
        e = signature()[0]
        for row in e.rows:
            if "max" in row:
                row["max"].reverse()
        self.verdict(e, 2)

    def test_wrong_universe_arity(self):
        e = signature()[0]
        for row in e.rows:
            if row.get("quot", {}).get("kind") == "lift":
                row["quot"]["levelParams"].pop()
        self.verdict(e, 1)

    def test_invalid_tags_are_not_primitives(self):
        for key in ("elim", [], {}, None):
            e = signature()[0]
            e.rows[-1]["quot"]["kind"] = key
            self.verdict(e, 2)

    def test_mismatched_name(self):
        e, names, *_ = signature()
        for row in e.rows:
            if row.get("in") == names["lift"]:
                row["str"]["str"] = "renamed"
        self.verdict(e, 1)


if __name__ == "__main__":
    unittest.main()
