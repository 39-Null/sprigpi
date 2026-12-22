"""Independent checks for type synthesis, suspended applications and nested blocks."""
from io import BytesIO
import unittest

from kernel import Budget, Normal
from sprigpi import decide
from stream import Decline
from test_families import install
from test_recursor import Block, bind, app, pi, lam, translate
from test_literals_indices import numbers
from test_sprigpi import Example


def nested(negative=False, capture=False, width=1, eta=False):
    """Build an independently checked parameterized container and a nested header.

    The recursor annotations in the nested block are placeholders. There is
    deliberately no evidence allowing the checker to publish its constants.
    """
    c = Block("Pocket")
    e = c.e
    c.spec.update(type=e.pi(e.type, e.type), numParams=1)
    c.rec.update(numParams=1)
    params = [("A", e.type)]
    fields = [("x", pi("z", "A", e.prop) if negative else "A")]
    result = app(e.const(c.name), "A")
    mk = e.const(c.constructor("mk", params, fields, result))
    prefix = params + [("P", pi("obj", result, c.out)),
                       ("k", bind(fields, app("P", app(mk, "A", "x"))))]
    c.rec["type"] = translate(e, bind(prefix + [("obj", result)], app("P", "obj")))
    c.rule(0, bind(prefix + fields, app("k", "x"), lam))
    install(c)

    b = Block("Plant")
    b.e = e
    b.name = e.name("Plant")
    b.rec_name = b.child("rec")
    aux = b.child("rec_1")
    if capture:
        e.rows.append(dict(axiom=dict(name=aux, type=e.type, levelParams=[], isUnsafe=False)))
    b.spec.update(name=b.name, all=[b.name], type=e.type, numNested=1,
                  isRec=True, hasEta=eta, hasProjections=eta)
    b.rec.update(name=b.rec_name, all=[b.name], levelParams=[e.name("v")],
                 type=e.type, numMotives=2)
    t = e.const(b.name)
    label = b.constructor("sprout", [], [("p", app(e.const(c.name), t))], t)
    b.rec["rules"] = [dict(ctor=label, nfields=width, rhs=e.type)]
    second = dict(b.rec, name=aux, rules=[])
    e.rows.append(dict(inductive=dict(types=[b.spec], ctors=b.ctors, recs=[b.rec] if capture else [second, b.rec])))
    return decide(BytesIO(e.bytes()))


def fold(n, variant):
    b, t, z, s = numbers()
    e = install(b)
    seed = e.prop if variant == "ill_typed" else z
    expr = app(e.const(b.rec_name, e.one), lam("i", t, t), seed,
               lam("i", t, lam("r", t, app(s, "r"))), e.expr("natVal", str(n)))
    term = translate(e, expr)
    if variant in ("discard", "ill_typed"):
        e.decl("discard", t, e.let(t, term, z))
    else:
        p = e.name("Predicate")
        e.rows.append(dict(axiom=dict(name=p, type=e.pi(t, e.prop), levelParams=[], isUnsafe=False)))
        goal = e.app(e.const(p), term)
        claim = e.name("witness")
        probe = term if variant == "same" else e.expr("natVal", str(n + 1))
        e.rows.append(dict(axiom=dict(name=claim, type=e.app(e.const(p), probe),
                                      levelParams=[], isUnsafe=False)))
        e.decl("test", goal, e.const(claim))
    return decide(BytesIO(e.bytes()))


class Depth(unittest.TestCase):
    def test_unknown_nested_block_is_never_certified(self):
        code, msg = nested()
        self.assertEqual(code, 2, msg)
        self.assertIn("nested recursor", msg)

    def test_negative_container(self):
        code, msg = nested(negative=True)
        self.assertEqual(code, 1, msg)
        self.assertIn("negative nested occurrence", msg)

    def test_nested_header_violations(self):
        for kwargs, why in ((dict(eta=True), "eta requires"),
                            (dict(capture=True), "reserved nested recursor"),
                            (dict(width=0), "nested rule field count")):
            with self.subTest(kwargs=kwargs):
                code, msg = nested(**kwargs)
                self.assertEqual(code, 1, msg)
                self.assertIn(why, msg)

    def test_closed_application_preserved(self):
        for variant, expected in (("discard", 0), ("same", 0), ("unknown", 2), ("ill_typed", 1)):
            with self.subTest(variant=variant):
                code, msg = fold(10**45 + 9, variant)
                self.assertEqual(code, expected, msg)

    def test_small_nonidentical_application_rejects(self):
        code, msg = fold(13, "unknown")
        self.assertEqual(code, 1, msg)

    def test_cycle_suspends_exact_redex_only(self):
        # Normalizer-level test. This raw lambda is not offered for typing.
        nf = Normal(Budget(400))
        nf.allow_suspension = True
        x = nf.make("V", 0)
        domain = nf.make("Rigid", ("D",), ())
        f = nf.make("Lam", domain, nf.make("App", x, x))
        value = nf.apply(f, f)
        self.assertEqual(nf.nodes[value], ("Deferred", f, f))
        self.assertEqual(nf.need[value], 0)
        self.assertTrue(nf.budget.pending_application)
        self.assertFalse(nf.active_beta)
        with self.assertRaises(Decline):
            nf.suspend(f, x)
        self.assertNotEqual(value, nf.suspend(f, domain))

    def test_ignored_arguments_still_checked(self):
        for wrong in (False, True):
            e = Example()
            k = e.lam(e.type, e.prop)
            arg = e.type if wrong else e.prop
            e.decl("keep", e.type, e.app(k, arg))
            code, msg = decide(BytesIO(e.bytes()))
            self.assertEqual(code, int(wrong), msg)

    def test_dependent_result_still_instantiated(self):
        for wrong in (False, True):
            e = Example()
            head = e.app(e.const(e.identity(), e.one), e.prop)
            e.decl("id", e.pi(e.prop, e.type if wrong else e.prop), head)
            code, msg = decide(BytesIO(e.bytes()))
            self.assertEqual(code, int(wrong), msg)

    def test_invalid_shared_argument(self):
        e = Example()
        # The identical argument is checked at two different expected types.
        k = e.lam(e.type, e.lam(e.prop, e.prop))
        e.decl("sharing", e.type, e.app(e.app(k, e.prop), e.prop))
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 1)
