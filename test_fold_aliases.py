"""A shared numeral in a dependent public argument may have two wire slots."""
from io import BytesIO
from unittest import TestCase

from test_families import install
from test_literals_indices import numbers
from test_wire import assume
from sprigpi import decide


def dependent(mode, count=8300):
    block, nat, zero, succ = numbers()
    e = install(block)
    family = assume(e, 'D', e.pi(nat, e.type))
    mk = assume(e, 'v', e.pi(nat, e.app(family, e.x)))
    take = e.lam(nat, e.lam(e.app(family, e.x), zero))
    left = e.lam(nat, e.lam(nat, e.y))
    discard = e.app(e.lam(nat, e.lam(nat, zero)), e.y)
    lhs = zero
    for i in range(count):
        slot = other = e.expr('natVal', str(i))
        if i == count // 2:
            if mode == 'meta':
                other = e.expr('mdata', {'expr': slot, 'data': {}})
            elif mode == 'copy':
                other = e.expr('natVal', str(i))
            elif mode == 'different':
                other = e.expr('natVal', str(i + 1))
            elif mode == 'wrong_type':
                other = e.prop
        # take i (v j) is well-typed precisely when the indices agree.
        arg = e.app(e.app(take, slot), e.app(mk, other))
        lhs = e.app(e.app(left, lhs), e.app(discard, arg))
    e.decl('result', e.pi(nat, e.pi(nat, e.app(family, lhs))),
           e.lam(nat, e.lam(nat, e.app(mk, zero))))
    return e.bytes()


class FoldAliases(TestCase):
    def test_same_number_in_distinct_slots(self):
        for mode in ('meta', 'copy'):
            code, reason = decide(BytesIO(dependent(mode)))
            self.assertEqual(code, 0, reason)

    def test_incompatible_indices_in_an_erased_argument(self):
        for mode in ('different', 'wrong_type'):
            code, reason = decide(BytesIO(dependent(mode)))
            self.assertNotEqual(code, 0, reason)
            short, detail = decide(BytesIO(dependent(mode, count=20)))
            self.assertEqual(short, 1, detail)

