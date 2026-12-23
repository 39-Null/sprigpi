"""Compare guarded levels with independent arithmetic on concrete inputs."""
from io import BytesIO
from itertools import product
import random
import unittest
from guarded import symbolic
from kernel import Budget
from sprigpi import decide
from stream import Decline
from test_packed import rotating, single_lane


def evaluate(level, xs):
    mask = sum(1 << k for k, x in enumerate(xs) if x)
    terms = [0]
    for bit, needed, height in level.atoms:
        if needed & mask == needed:
            terms.append(height + (xs[bit.bit_length() - 1] - 1 if bit else 0))
    return max(terms)


class Wide(unittest.TestCase):
    def test_concrete_evaluation(self):
        rng = random.Random(508)
        for n in range(1, 6):
            zero, params = symbolic(n, Budget())
            samples = tuple(product((0, 1, 2, 11), repeat=n))
            levels = [zero, *params]
            values = [(0,) * len(samples), *zip(*samples)]
            for _ in range(120):
                i, j = rng.choices(range(len(levels)), k=2)
                a, b = levels[i], levels[j]
                x, y = values[i], values[j]
                kind = rng.randrange(3)
                if kind == 0:
                    v = a.succ()
                    expected = tuple(k + 1 for k in x)
                elif kind == 1:
                    v = a.join(b)
                    expected = tuple(map(max, x, y))
                else:
                    v = a.imax(b)
                    expected = tuple(max(s, t) if t else 0 for s, t in zip(x, y))
                self.assertEqual(tuple(evaluate(v, s) for s in samples), expected)
                self.assertEqual(v.may_zero, min(expected) == 0)
                self.assertEqual(v.zero, max(expected) == 0)
                levels.append(v)
                values.append(expected)

    def test_mask_and_successor(self):
        z, (x, y, w) = symbolic(3, Budget())
        self.assertEqual(x.imax(y).imax(w), y.imax(w).join(x.imax(y).imax(w)))
        self.assertEqual(x.imax(z).succ(), z.succ())
        self.assertEqual(x.join(y).imax(w), x.imax(w).join(y.imax(w)))
        self.assertEqual(x.succ().join(y.succ()), x.join(y).succ())
        self.assertNotEqual(x.imax(y), x.join(y))

    def test_high_bits(self):
        for n in (9, 33, 65, 100, 128):
            code, msg = decide(BytesIO(single_lane(n).bytes()))
            self.assertEqual(code, 0, msg)
            for slot in (0, n // 2, n - 1):
                code, msg = decide(BytesIO(single_lane(n, slot).bytes()))
                self.assertEqual(code, 2, msg)
        self.assertEqual(decide(BytesIO(single_lane(129).bytes()))[0], 2)

    def test_reordering_and_bad_calls(self):
        self.assertEqual(decide(BytesIO(rotating(12).bytes()))[0], 0)
        for wrong in ("duplicate", "short", "long", "swap"):
            self.assertNotEqual(decide(BytesIO(rotating(12, wrong).bytes()))[0], 0)

    def test_limits(self):
        _, u = symbolic(12, Budget(12))
        with self.assertRaises(Decline):
            u[0].join(u[1])
        with self.assertRaises(Decline):
            u[0].join(symbolic(12, Budget())[1][0])
        with self.assertRaises(Decline):
            symbolic(129, Budget())
        self.assertEqual(decide(BytesIO(single_lane(90).bytes()), limit=75)[0], 2)
