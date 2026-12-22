"""A deep fold must not switch unrelated short binary terms to a special rule."""
from io import BytesIO
from unittest import TestCase

from test_families import install
from test_literals_indices import numbers
from test_wire import assume
from sprigpi import decide


def followup(place, last_successor, depth=8300, steps=2):
    block, nat, zero, succ = numbers()
    e = install(block)
    family = assume(e, "Q", e.pi(nat, e.type))
    proof = assume(e, "seed", e.app(family, zero))
    left = e.lam(nat, e.lam(nat, e.y))
    drop = e.app(e.lam(nat, e.lam(nat, zero)), e.y)
    folded = zero
    for i in range(depth):
        term = e.app(drop, e.expr("natVal", str(i)))
        folded = e.app(e.app(left, folded), term)

    def short(base):
        # (fun a b => b) discards the prefix. The last argument alone
        # determines whether the resulting type is Q zero or Q (succ zero).
        right = e.lam(nat, e.lam(nat, e.x))
        for i in range(steps):
            end = e.app(succ, zero) if i == steps-1 and last_successor else zero
            base = e.app(e.app(right, base), end)
        return base

    result = short(folded) if place == "inside" else folded
    e.decl("deep", e.pi(nat, e.pi(nat, e.app(family, result))),
           e.lam(nat, e.lam(nat, proof)))
    if place == "later":
        e.decl("check", e.app(family, short(zero)), proof)
    return e.bytes()


class AfterDeepScope(TestCase):
    def test_shallow_binary_after_deep_scope(self):
        for place in ("later", "inside"):
            for last in (False, True):
                with self.subTest(place=place, last=last):
                    result, detail = decide(BytesIO(followup(place, last)))
                    self.assertEqual(result, int(last), detail)

