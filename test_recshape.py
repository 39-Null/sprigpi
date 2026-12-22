"""End-to-end checks for one-way, checked parameter-domain restoration."""
from io import BytesIO
import unittest

from recursor import validate_recursor
from sprigpi import decide
from stream import Decline, Reader
from test_families import install
from test_recursor import Block, app, bind, lam, pi, translate


def family(*, dependent=False, indexed=False, wrapper="def", declaration="wrapped",
           signature="bare", rule="bare", ctor="wrapped", bad_index=False,
           bad_body=False, wrong_fields=False):
    # Build a family over a function space, or over a type C A B using
    # three previous parameters. The field is a proposition P. In the
    # indexed form, the constructor returns the family at exactly P.
    b = Block("Packet")
    e = b.e
    u = e.name("level")
    sort = e.expr("sort", e.level("param", u))
    ty = e.pi(sort, sort)
    if wrapper == "axiom":
        alias = e.name("PlainFunction")
        e.rows.append(dict(axiom=dict(name=alias, type=ty, levelParams=[u], isUnsafe=False)))
    elif wrapper == "computed":
        # Definitionally an identity, but outside the certified syntactic shape.
        alias = e.decl("Repack", ty, e.lam(sort, e.let(sort, e.x, e.x)), (u,))
    else:
        alias = e.decl("Repack", ty, e.lam(sort, e.x), (u,), wrapper)
    wrap = e.const(alias, e.one)
    if dependent:
        base = [("A", e.type), ("B", e.type), ("C", pi("a", e.type, pi("b", e.type, e.type)))]
        bare = app("C", "A", "B")
        wrong = app("C", "B", "A")
    else:
        base = []
        bare = pi("p", e.prop, e.prop)
        wrong = pi("p", e.prop, "p")

    def params(mode):
        variants = {
            "wrapped": app(wrap, bare),
            "bare": bare,
            "wrong": wrong,
            "other": app(wrap, wrong),
            "wrong_level": app(e.const(alias, 0), bare),
            "missing_level": app(e.const(alias), bare),
            "nested": app(wrap, app(wrap, bare)),
            "dangling": e.expr("bvar", len(base)),
        }
        return base + [("x", variants[mode])]

    names = [k for k, _ in params(declaration)]
    index = [("i", e.prop)] if indexed else []
    indices = ["i"] if indexed else []
    n = len(names)
    b.spec.update(numParams=n, numIndices=len(index),
                  type=translate(e, bind(params(declaration) + index, e.type)))
    b.rec.update(numParams=n, numIndices=len(index))
    packet = app(e.const(b.name), *names)
    fields = [("P", e.prop)]
    ret = app(packet, "P") if indexed else packet
    mk = e.const(b.constructor("make", params(ctor), fields, ret))
    claim = app(mk, *names, "P")
    major = app(packet, "i") if indexed else packet
    index_args = [pi("q", "P", "P") if bad_index else "P"] if indexed else []
    conclusion = app("m", *index_args, claim)
    motive = bind(index + [("z", major)], b.out)
    minor = bind([("P", e.type)] if wrong_fields else fields, conclusion)
    post = [("m", motive), ("k", minor)]
    b.rec["type"] = translate(e, bind(params(signature) + post + index + [("z", major)],
                                      app("m", *indices, "z")))
    result = app("k", pi("q", "P", "P") if bad_body else "P")
    b.rule(0, bind(params(rule) + post + fields, result, lam))
    return b


class RecShape(unittest.TestCase):
    def run_case(self, allowed, **kwargs):
        code, reason = decide(BytesIO(install(family(**kwargs)).bytes()))
        self.assertIn(code, allowed, reason)
        return reason

    def test_type_and_rule_variants(self):
        for dependent in (False, True):
            for indexed in (False, True):
                for signature in ("bare", "wrapped"):
                    for rule in ("bare", "wrapped"):
                        for ctor in ("bare", "wrapped"):
                            with self.subTest(dependent=dependent, indexed=indexed,
                                              signature=signature, rule=rule, ctor=ctor):
                                self.run_case({0}, dependent=dependent, indexed=indexed,
                                              signature=signature, rule=rule, ctor=ctor)

    def test_untrusted_head(self):
        for head in ("opaque", "axiom", "computed"):
            with self.subTest(head=head):
                self.assertIn("signature", self.run_case({2}, wrapper=head))

    def test_parameter_domain_must_match(self):
        for dependent in (False, True):
            for mismatch in ("wrong", "other", "wrong_level", "missing_level", "nested", "dangling"):
                for place in ("rule", "signature"):
                    with self.subTest(place=place, mismatch=mismatch, dependent=dependent):
                        self.run_case({1, 2}, dependent=dependent, **{place: mismatch})

    def test_checked_source_must_be_well_typed(self):
        for mismatch in ("wrong_level", "missing_level", "dangling"):
            for place in ("declaration", "ctor"):
                with self.subTest(place=place, mismatch=mismatch):
                    self.run_case({1, 2}, **{place: mismatch})

    def test_does_not_insert_untrusted_wrappers(self):
        # Both correct-level and forged wrappers on the exported side stay
        # outside the supported subset when absent from the source domain.
        for place in ("signature", "rule"):
            for mode in ("wrapped", "wrong_level", "nested"):
                with self.subTest(place=place, mode=mode):
                    self.run_case({2}, declaration="bare", ctor="bare", **{place: mode})

    def test_indices_fields_and_body_still_checked(self):
        for error in ("bad_index", "bad_body", "wrong_fields"):
            with self.subTest(error=error):
                self.run_case({1, 2}, dependent=True, indexed=True, **{error: True})

    def test_cannot_erase_two_layers_at_once(self):
        self.run_case({2}, declaration="nested", ctor="nested")

    def test_raw_validation_needs_checked_family_even_with_known_identity(self):
        b = family()
        r = Reader()
        list(r.read(BytesIO(install(b).bytes())))
        r.sort_identities.add(("Repack",))
        with self.assertRaisesRegex(Decline, "signature"):
            validate_recursor(r, b.spec, b.ctors, b.rec)

    def test_reduction_inspects_the_expected_field(self):
        for indexed in (False, True):
            with self.subTest(indexed=indexed):
                b = family(indexed=indexed)
                e = install(b)
                identity = lam("T", e.prop, "T")
                proposition = pi("Q", e.prop, pi("q", "Q", "Q"))
                arguments = [proposition] if indexed else []
                indices = [("P", e.prop)] if indexed else []
                major_ty = app(e.const(b.name), identity, *(["P"] if indexed else []))
                motive = bind(indices + [("h", major_ty)], e.prop, lam)
                obj = app(e.const(b.ctors[0]["name"]), identity, proposition)
                ty = translate(e, app(e.const(b.rec_name, e.one),
                                      identity, motive, identity, *arguments, obj))
                proof = translate(e, lam("Q", e.prop, lam("q", "Q", "q")))
                e.decl("identityProof", ty, proof)
                code, reason = decide(BytesIO(e.bytes()))
                self.assertEqual(code, 0, reason)
                e.decl("forgedProof", ty, e.prop)
                code, reason = decide(BytesIO(e.bytes()))
                self.assertEqual(code, 1, reason)


if __name__ == "__main__":
    unittest.main()
