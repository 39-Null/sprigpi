"""End-to-end conversion examples built without Arena inputs."""
from io import BytesIO
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from sprigpi import decide
from test_conversion import transport
from test_families import install
from test_recursor import app, bind, choice, lam, pi, relation
from test_sprigpi import Example


def root_definition(e, ty, body, params=()):
    e.rows.append({"def": dict(name=0, type=ty, value=body, levelParams=list(params),
                               hints="abbrev", safety="safe", all=[0])})


def root_family():
    e = Example()
    name = e.name
    with patch("test_recursor.Example", return_value=e), patch.object(
            e, "name", side_effect=lambda s: 0 if s == "Direction" else name(s)):
        b = choice()
    return b


def conversion(proof_index=True, different_minor=False, reverse=False):
    b = relation(True)
    e = install(b)
    u = 0 if proof_index else e.one
    rel = e.const(b.name, u)
    refl = e.const(b.ctors[0]["name"], u)
    rec = e.const(b.rec_name, e.one, u)
    indices = [("i", "A"), ("p", app(rel, "A", "a", "i"))]
    g = bind(indices, e.prop)
    args = [("A", e.prop if proof_index else e.type), ("a", "A"), ("g", g), ("f", g),
            ("predicate", pi("fn", g, e.prop))]
    minor = app("f" if different_minor else "g", "a", app(refl, "A", "a"))
    partial = app(rec, "A", "a", bind(indices, e.prop, lam), minor)
    x, y = app("predicate", "g"), app("predicate", partial)
    if reverse:
        x, y = y, x
    return transport(e, args, x, y)


class RootAndEta(TestCase):
    def verdict(self, e, *allowed):
        code, msg = decide(BytesIO(e.bytes()))
        self.assertIn(code, allowed, msg)

    def test_named_and_anonymous_unfolding(self):
        e = Example()
        root_definition(e, e.type, e.prop)
        e.decl("later", e.const(0), e.pi(e.prop, e.x))
        self.verdict(e, 0)

    def test_root_definition_is_not_special(self):
        e = Example()
        root_definition(e, e.type, e.prop)
        e.decl("notAProof", e.const(0), e.prop)
        self.verdict(e, 1)

    def test_root_polymorphic_identity(self):
        e = Example()
        level = e.name("level")
        domain = e.expr("sort", e.level("param", level))
        root_definition(e, e.pi(domain, domain), e.lam(domain, e.x), [level])
        e.decl("use", e.type, e.app(e.const(0, e.one), e.prop))
        self.verdict(e, 0)

    def test_duplicate_root(self):
        e = Example()
        root_definition(e, e.type, e.prop)
        root_definition(e, e.type, e.prop)
        self.verdict(e, 1)

    def test_self_reference(self):
        e = Example()
        root_definition(e, e.type, e.const(0))
        self.verdict(e, 1, 2)

    def test_anonymous_family(self):
        b = root_family()
        e = install(b)
        e.decl("select", e.const(0), e.const(b.ctors[0]["name"]))
        self.verdict(e, 0)

    def test_family_collides_with_definition(self):
        b = root_family()
        root_definition(b.e, b.e.type, b.e.prop)
        self.verdict(install(b), 1)

    def test_recursor_collision(self):
        b = root_family()
        b.e.decl("rec", b.e.type, b.e.prop)
        self.verdict(install(b), 1)

    def test_root_family_wrong_result(self):
        b = root_family()
        e = install(b)
        e.decl("wrong", e.prop, e.const(b.ctors[0]["name"]))
        self.verdict(e, 1)

    def test_anonymous_binder_stays_unsupported(self):
        e = Example()
        root_definition(e, e.type, e.prop, [0])
        self.verdict(e, 2)

    def test_partial_k_uses_proof_irrelevance_in_both_directions(self):
        for reverse in (False, True):
            with self.subTest(reverse=reverse):
                self.verdict(conversion(reverse=reverse), 0)

    def test_unrelated_minors_or_arbitrary_data_indices_do_not_convert(self):
        for proof, different, reverse in product((False, True), repeat=3):
            if proof and not different:
                continue
            with self.subTest(proof=proof, different=different, reverse=reverse):
                self.verdict(conversion(proof, different, reverse), 1, 2)
