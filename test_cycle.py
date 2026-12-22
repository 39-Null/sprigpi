"""Independent end-to-end witnesses for rigid congruence and recurrence."""
from io import BytesIO
from unittest import TestCase
from unittest.mock import patch

from sprigpi import decide
from test_families import box, install
from test_literals_indices import numbers, indexed
from test_recursor import choice, app, lam, pi, translate, bind, relation
from test_wire import assume


def altered(mode):
    b = choice()
    e = b.e
    t = e.const(b.name)
    x, y = (e.const(c["name"]) for c in b.ctors)
    prefix = [("m", pi("x", t, b.out)), ("a", app("m", x)), ("b", app("m", y))]
    target = y if mode == "different major" else x
    minor = app(e.const(b.rec_name, b.w), "m", "a", "b", y) if mode == "other minor" else "b"
    term = app(e.const(b.rec_name, b.w), "m", "a", minor, target)
    if mode in ("erased", "identity"):
        term = app(lam("t", app("m", x), "a" if mode == "erased" else "t"), term)
    if mode == "unknown":
        term = e.const(e.name("unregistered"))
    b.rec["rules"][0]["rhs"] = translate(e, bind(prefix, term, lam))
    return install(b)


def origins(proof, shared=True):
    b = box()
    e = install(b)
    t = e.const(b.name)
    a = assume(e, "A", e.prop if proof else e.type)
    x, y = assume(e, "x", a), assume(e, "y", a)
    op = assume(e, "op", e.pi(a, t))
    op2 = op if shared else assume(e, "other", e.pi(a, t))

    def field(f, value):
        return e.expr("proj", dict(idx=0, typeName=b.name, struct=e.app(f, value)))

    e.decl("bridge", e.pi(field(op, x), field(op2, y)), e.lam(field(op, x), e.x))
    return e


class Rules(TestCase):
    def check(self, e, code, detail=""):
        result, text = decide(BytesIO(e.bytes()))
        self.assertEqual(result, code, text)
        self.assertIn(detail, text)

    def test_equal_redex_after_beta(self):
        for mode in ("literal", "identity"):
            self.check(altered(mode), 1, "nondecreasing recursor rule")

    def test_dead_branch(self):
        self.check(altered("erased"), 2)

    def test_no_false_cycle(self):
        for mode in ("different major", "other minor", "unknown"):
            self.check(altered(mode), 2)

    def test_predecessor_and_indexed_calls(self):
        # Genuine structural rules must stay on the validated path.
        with patch("families.check_cycle", side_effect=AssertionError):
            for b in (choice(), numbers()[0], indexed()[0], relation(True), box()):
                self.check(install(b), 0)

    def test_data_inputs_are_not_proofs(self):
        self.check(origins(False), 2)

    def test_distinct_functions(self):
        self.check(origins(True, shared=False), 2)

    def test_common_function_on_proofs(self):
        self.check(origins(True), 0)
