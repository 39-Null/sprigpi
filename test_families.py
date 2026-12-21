"""Independent end-to-end checks, including malformed family declarations."""
from io import BytesIO
import unittest

from sprigpi import decide
from test_sprigpi import Example
from test_recursor import choice, relation, bind, Block, translate, pi, app, lam


def box():
    b = Block("Wrapper")
    e = b.e
    b.spec.update(type=e.type, hasEta=True, hasProjections=True)
    t = e.const(b.name)
    mk = e.const(b.constructor("wrap", [], [("value", e.prop)], t))
    args = [("f", pi("x", t, b.out)),
            ("wrap", pi("a", e.prop, app("f", app(mk, "a"))))]
    b.rec["type"] = translate(e, bind(args + [("major", t)], app("f", "major")))
    b.rule(0, bind(args + [("a", e.prop)], app("wrap", "a"), lam))
    return b


def install(b):
    b.e.rows.append(dict(inductive=dict(types=[b.spec], ctors=b.ctors, recs=[b.rec])))
    return b.e


class Families(unittest.TestCase):
    def verdict(self, sample, expected):
        code, message = decide(BytesIO(sample.bytes()))
        self.assertEqual(code, expected, message)

    def test_ordinary_signatures(self):
        for b in (choice(), choice(large=False), relation(True), relation(False), box()):
            self.verdict(install(b), 0)

    def test_invalid_signature_cannot_supply_a_proof(self):
        b = choice()
        b.rec["type"] = b.e.prop
        self.verdict(install(b), 2)

    def test_duplicate_names(self):
        b = choice()
        b.ctors[1]["name"] = b.ctors[0]["name"]
        self.verdict(install(b), 1)

    def test_inconsistent_number_of_fields(self):
        b = choice()
        b.ctors[0]["numFields"] = 1
        self.verdict(install(b), 1)

    def test_illegal_recursive_field(self):
        b = box()
        e = b.e
        t = e.const(b.name)
        b.ctors[0]["type"] = e.pi(e.pi(t, e.prop), t)
        self.verdict(install(b), 1)

    def test_constructor_projection(self):
        b = box()
        e = install(b)
        t = e.const(b.name)
        obj = e.app(e.const(b.ctors[0]["name"]), e.pi(e.prop, e.x))
        field = e.expr("proj", dict(idx=0, typeName=b.name, struct=obj))
        e.decl("identity", e.pi(t, e.prop),
               e.lam(t, e.expr("proj", dict(idx=0, typeName=b.name, struct=e.x))))
        e.decl("extract", e.prop, field)
        self.verdict(e, 0)
        e.decl("outOfBounds", e.prop, e.expr("proj", dict(idx=1, typeName=b.name, struct=obj)))
        self.verdict(e, 1)

    def test_projection_flag(self):
        b = box()
        b.spec.update(hasEta=False, hasProjections=False)
        e = install(b)
        t = e.const(b.name)
        projection = e.expr("proj", dict(idx=0, typeName=b.name, struct=e.x))
        e.decl("unavailable", e.pi(t, e.prop), e.lam(t, projection))
        self.verdict(e, 1)

    def test_iota(self):
        for which in (0, 1):
            b = choice()
            e = install(b)
            t = e.const(b.name)
            a, d = (e.const(c["name"]) for c in b.ctors)
            # Eliminate into Type, then use the result as the annotation.
            result = translate(e, app(e.const(b.rec_name, e.level("succ", e.one)),
                                     lam("x", t, e.type), e.prop, t, (a, d)[which]))
            e.decl("selected", result, (e.pi(e.prop, e.x), a)[which])
            self.verdict(e, 0)

    def test_axiom_scope(self):
        e = Example()
        n = e.name("Carrier")
        e.rows.append(dict(axiom=dict(name=n, levelParams=[], type=e.type, isUnsafe=False)))
        t = e.const(n)
        e.decl("id", e.pi(t, t), e.lam(t, e.x))
        self.verdict(e, 0)
        e.rows.append(dict(axiom=dict(name=e.name("bad"), levelParams=[], type=e.x, isUnsafe=False)))
        self.verdict(e, 1)

    def test_metadata_preserves_typing(self):
        e = Example()
        expr = e.expr("mdata", dict(expr=e.prop, data={}))
        e.decl("aliased", e.type, expr)
        self.verdict(e, 0)
        e.decl("wrong", e.prop, expr)
        self.verdict(e, 1)

    def test_late_encoding_error_after_unsupported_syntax(self):
        for literal in ("fa0", "FE", "0xff", "zz", [1, 2]):
            e = Example()
            e.expr("natVal", "0")
            e.expr("byteArrayVal", literal)
            self.verdict(e, 1)
        e = Example()
        e.expr("byteArrayVal", "abcd")
        self.verdict(e, 2)


if __name__ == "__main__":
    unittest.main()
