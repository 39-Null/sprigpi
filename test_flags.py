"""Synthetic truth tables for Lean 3.2.0 inductive requests and recursor summaries."""
from itertools import product
import unittest

from flags import validate_flags
from stream import Decline, Reject


KEYS = {"I": "isImpredicative", "K": "isK", "P": "hasProjections",
        "E": "hasEta", "L": "hasLargeElim"}


def request(bits):
    return {key: letter in bits for letter, key in KEYS.items()}


def shape(bits, **facts):
    info = dict(always_prop=False, may_prop=False, indices=0, num_ctors=1,
                num_fields=0, recursive=False, field_proofs=True, mutual=False,
                rec_k="K" in bits, excess_levels=int("L" in bits))
    info.update(facts)
    info.setdefault("rec_has_rules", "L" in bits and info["num_ctors"] != 0)
    return info


class FeatureTests(unittest.TestCase):
    def allowed(self, choices, **facts):
        """Enumerate all 32 flag sets against an explicit list of legal requests."""
        for selection in product((False, True), repeat=5):
            bits = "".join(key for key, on in zip(KEYS, selection) if on)
            flags, args = request(bits), shape(bits, **facts)
            with self.subTest(bits=bits, facts=facts):
                if bits in choices:
                    before = dict(flags)
                    validate_flags(flags, **args)
                    self.assertEqual(flags, before)
                else:
                    with self.assertRaises(Reject):
                        validate_flags(flags, **args)

    def test_never_proposition(self):
        self.allowed({"", "P", "PE", "L", "PL", "PEL"}, num_fields=2, field_proofs=False)
        for attrs in (dict(indices=1), dict(num_ctors=0), dict(num_ctors=2)):
            self.allowed({"", "L"}, **attrs)
        self.allowed({"", "P", "L", "PL"}, num_fields=1, field_proofs=False, recursive=True)

    def test_can_be_proposition(self):
        # The sole field lives at the family's own level. It is a proof exactly
        # when that level is zero. Its all-assignment proof predicate is false.
        self.allowed({"", "P", "PE", "PEL"}, may_prop=True, num_fields=1, field_proofs=False)
        self.allowed({"", "L"}, may_prop=True, num_ctors=0)
        self.allowed({""}, may_prop=True, num_ctors=2)
        self.allowed({""}, may_prop=True, indices=1)

    def test_fixed_proposition(self):
        prop = dict(always_prop=True, may_prop=True)
        self.allowed({"", "I", "L"}, num_ctors=0, **prop)
        self.allowed({"", "I"}, num_ctors=2, **prop)
        self.allowed({"", "K", "I", "IK", "P", "PE", "KP", "KPE", "KL", "KPL", "KPEL", "PEL"},
                     **prop)
        self.allowed({"", "K", "I", "IK", "KL"}, indices=1, **prop)
        self.allowed({"", "I", "P", "PE", "PEL"}, num_fields=1, **prop)
        self.allowed({"", "I", "P"}, num_fields=1, recursive=True, **prop)
        self.allowed({"I"}, num_fields=1, field_proofs=False, **prop)

    def test_mutual_type_local_restrictions(self):
        self.allowed({"", "I"}, num_ctors=0, always_prop=True, may_prop=True, mutual=True)
        self.allowed({"", "I", "P"}, always_prop=True, may_prop=True, mutual=True,
                     num_fields=1, recursive=True)
        self.allowed({"", "P", "L", "PL"}, mutual=True, num_fields=2, recursive=True)

    def test_recursor_metadata_is_checked_in_both_directions(self):
        for bits, facts in [("", {}), ("K", {"always_prop": True, "may_prop": True}),
                            ("KL", {"always_prop": True, "may_prop": True}),
                            ("L", {}), ("L", {"num_ctors": 0}), ("PEL", {})]:
            original = shape(bits, **facts)
            for key in ("rec_k", "rec_has_rules", "excess_levels"):
                broken = dict(original)
                broken[key] = 1-original[key] if key == "excess_levels" else not original[key]
                with self.subTest(bits=bits, field=key), self.assertRaises(Reject):
                    validate_flags(request(bits), **broken)
        for excess in (-1, 2):
            with self.assertRaises(Reject):
                validate_flags(request("L"), **shape("L", excess_levels=excess))

    def test_unknown_facts_cannot_authorize_a_feature(self):
        for key in KEYS.values():
            flags = request("")
            flags.pop(key)
            with self.assertRaises(Decline):
                validate_flags(flags, **shape(""))
            flags[key] = 0
            with self.assertRaises(Decline):
                validate_flags(flags, **shape(""))
        with self.assertRaises(Decline):
            validate_flags(request("K"), **shape("K", may_prop=True, always_prop=True, num_fields=None))
        for invalid in (dict(rec_k=1), dict(may_prop=None), dict(field_proofs=[]), dict(indices=False)):
            with self.assertRaises(Decline):
                validate_flags(request(""), **shape("", **invalid))


if __name__ == "__main__":
    unittest.main()
