"""Build small arithmetic proofs using only functions. The checker knows no numerals."""

import io
import unittest

from sprigpi import decide
from test_sprigpi import Example


def arithmetic(pairs):
    """Check P(encoded result) -> P(calculation) for every predicate P."""
    e = Example()
    z, s = e.x, e.y
    a, m, n = (e.expr("bvar", i) for i in range(2, 5))
    endo = e.pi(e.x, e.y)  # In the context of a single carrier A.
    numeral = e.pi(e.type, e.pi(endo, e.pi(s, a)))

    def church(body):
        return e.lam(e.type, e.lam(endo, e.lam(s, body)))

    def call(f, *args):
        for arg in args:
            f = e.app(f, arg)
        return f

    numerals = {}

    def literal(k):
        if k not in numerals:
            body = z
            for _ in range(k):
                body = e.app(s, body)
            numerals[k] = e.const(e.decl(f"church{k}", numeral, church(body)))
        return numerals[k]

    op_type = e.pi(numeral, e.pi(numeral, numeral))

    def op(name, body):
        value = e.lam(numeral, e.lam(numeral, church(body)))
        return e.const(e.decl(name, op_type, value))

    plus = op("plus", call(n, a, s, call(m, a, s, z)))
    times = op("times", call(n, a, call(m, a, s), z))
    predicate = e.pi(numeral, e.prop)
    for i, j in pairs:
        for name, fn, result in (("sum", plus, i + j), ("product", times, i * j)):
            actual = call(fn, literal(i), literal(j))
            premise = e.app(e.x, literal(result))
            claim = e.pi(predicate, e.pi(premise, e.app(e.y, actual)))
            proof = e.lam(predicate, e.lam(premise, e.x))
            e.decl(f"{name}_{i}_{j}", claim, proof, tag="thm")
    return e.bytes()


class Arithmetic(unittest.TestCase):
    def test_encoded_sum_and_product(self):
        data = arithmetic((i, j) for i in range(6) for j in range(6))
        code, detail = decide(io.BytesIO(data))
        self.assertEqual(code, 0, detail)


if __name__ == "__main__":
    unittest.main()
