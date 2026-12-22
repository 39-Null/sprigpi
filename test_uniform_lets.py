"""Fresh open function chains, independent of any external export."""
from io import BytesIO
import unittest
from unittest.mock import patch
from kernel import Pass
from sprigpi import decide
from test_sprigpi import Example


def chain(n, *, bad=None, at=-1):
    e = Example()
    d = e.pi(e.prop, e.prop)
    tail = e.x
    out = d
    if bad == "tail-free":
        tail = e.expr("bvar", n + 1)
    if bad == "outer-type":
        out = e.prop
    if bad == "dependent-result":
        # The final identity function has a domain depending on the last
        # let. The abstract local must not escape as a closed result.
        q = e.pi(e.prop, e.x)
        tail = e.lam(e.app(e.x, q), e.x)
    if bad == "tail-type":
        tail = e.prop
    for i in reversed(range(n)):
        # a : Prop -> Prop. Every next function applies a to the
        # previous function's result. The outer variable shifts each time.
        a = e.expr("bvar", i+1)
        rhs = e.lam(e.prop, e.app(a, e.app(e.y, e.x) if i else e.x))
        ann = d
        if i == at:
            if bad == "rhs":
                rhs = e.prop
            elif bad == "free":
                rhs = e.expr("bvar", i+1)
            elif bad == "domain":
                ann = e.type
            elif bad == "body":
                rhs = e.lam(e.prop, e.app(e.x, e.x))
            elif bad == "missing":
                rhs = e.const(e.name("unknown"))
        tail = e.let(ann, rhs, tail)
    e.decl("compose", e.pi(d, out), e.lam(d, tail))
    return e.bytes()


class UniformLets(unittest.TestCase):
    def test_long_chain_closed_result(self):
        for n in (100, 127, 257, 1024):
            code, msg = decide(BytesIO(chain(n)))
            self.assertEqual(code, 0, (n,msg))

    def test_short_keeps_original_pass(self):
        with patch.object(Pass, "_long_uniform_let", side_effect=AssertionError("unneeded retry")):
            for n in (1, 18, 50):
                self.assertEqual(decide(BytesIO(chain(n)))[0], 0)

    def test_all_rhs_are_checked_in_scope(self):
        for bad in ("free", "rhs", "body", "missing", "domain"):
            for at in (0, 94, 96, 135, 198):
                code, msg = decide(BytesIO(chain(199,bad=bad,at=at)))
                self.assertNotEqual(code, 0, (bad,at,msg))

    def test_tail_scope_and_type(self):
        for bad in ("outer-type", "tail-free", "tail-type", "dependent-result"):
            code, msg = decide(BytesIO(chain(130,bad=bad)))
            self.assertNotEqual(code, 0, (bad,msg))
            if bad == "dependent-result":
                self.assertIn("dependent residual",msg)

    def test_budget_is_not_refunded(self):
        raw = chain(188)
        code, msg = decide(BytesIO(raw))
        self.assertEqual(code,0)
        used = int(msg.split(" steps")[0].split()[-1])
        code, msg = decide(BytesIO(raw),limit=used-1)
        self.assertEqual(code,2,msg)
        self.assertIn("work budget",msg)


if __name__ == "__main__":
    unittest.main()
