"""Long chains of checked assignments, including high de Bruijn indices."""
from io import BytesIO
import unittest
from sprigpi import decide
from test_sprigpi import Example


def chain(n, *, use=None, expect_second=False, broken=False, flip=False):
    e = Example()
    def opaque(s, ty):
        i = e.name(s)
        e.rows.append(dict(axiom=dict(name=i, levelParams=[], type=ty, isUnsafe=False)))
        return e.const(i)
    a = opaque("A", e.type)
    b = opaque("B", e.type)
    x = opaque("x", a)
    f = opaque("F", e.pi(e.type, e.type))
    ref = e.expr("bvar", n - 1 if use is None else use)
    val = e.app(f, ref)
    for i in range(n - 1, -1, -1):
        rhs = a if not i else b if i == 1 else e.x
        if broken and i == n // 2:
            rhs = x
        if flip and i == n - 2:
            rhs = a
        val = e.let(e.type, rhs, val)
    refname = e.decl("subject", e.type, val)
    # Force replay under a fresh declaration by transporting a local proof.
    want = e.app(f, b if expect_second else a)
    e.decl("transport", e.pi(e.const(refname), want), e.lam(e.const(refname), e.x))
    return e.bytes()


class LongLet(unittest.TestCase):
    def test_overflow_boundary(self):
        for n in (127, 128, 129, 65537):
            code, msg = decide(BytesIO(chain(n)))
            self.assertEqual(code, 0, msg)
            self.assertEqual(decide(BytesIO(chain(n, use=n-2)))[0], 1)

    def test_last_slot_and_break(self):
        self.assertEqual(decide(BytesIO(chain(500, use=0, expect_second=True)))[0], 0)
        self.assertEqual(decide(BytesIO(chain(500, use=0, flip=True)))[0], 0)
        self.assertEqual(decide(BytesIO(chain(500, use=0, flip=True, expect_second=True)))[0], 1)

    def test_no_skipped_invalid_assignment(self):
        self.assertEqual(decide(BytesIO(chain(200, broken=True)))[0], 1)
        self.assertEqual(decide(BytesIO(chain(500, use=500)))[0], 1)
        self.assertEqual(decide(BytesIO(chain(5000)), limit=1024)[0], 2)
