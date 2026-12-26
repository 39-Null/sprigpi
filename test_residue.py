"""Independent typed producers and consumers assembled from elementary folds."""
from io import BytesIO
from unittest import TestCase
from unittest.mock import patch

from sprigpi import decide
from test_families import install
from test_literals_indices import numbers
from test_positive import equality, pair
from test_recursor import app, lam, pi, translate


def sample(m, n, p, seed=1, *, offset=0, alter=""):
    family, nat, zero, succ = numbers()
    e = install(family)
    eq, refl = equality(e)
    name, frame, mk = pair(e)
    rec = e.const(family.rec_name, e.one)

    def first(x):
        return e.expr("proj", dict(typeName=name, idx=0, struct=x))

    def lit(k):
        return e.expr("natVal", str(k))

    def fold(field, start, change):
        record = app(frame, field, nat)
        def pack(value):
            return app(mk, field, nat, value, zero)
        return translate(e, app(rec, lam("j", nat, record), pack(start),
                                lam("i", nat, lam("ih", record, pack(change)))))

    add = fold(pi("x", nat, nat), lam("x", nat, "x"),
               lam("x", nat, app(succ, app(first(e.y), "x"))))
    plus = first(e.app(add, first(e.x)))
    val = zero
    for _ in range(m):
        val = e.app(plus, val)
    power = fold(nat, lit(seed), val)
    subject = first(e.app(power, lit(n)))

    def match(j, arg):
        if j == p:
            # The two arguments and the j Nat branches intervene.
            prior = first(e.expr("bvar", 2 + j * 2))
            return app(prior, app(succ, arg) if alter == "tail" else arg, "h")
        outcome = lit(j + int(alter == "leaf" and j == p-1))
        x = "x" + str(j)
        return app(rec, lam("z", nat, nat), outcome,
                   lam(x, nat, lam("unused", nat, match(j+1, x))), arg)

    field = pi("m", nat, pi("h", nat, nat))
    aux = fold(field, lam("m", nat, lam("h", nat, zero)),
               lam("m", nat, lam("h", nat, match(0, "m"))))
    value = e.y
    for _ in range(2*p - 1 + int(alter == "fuel")):
        value = translate(e, app(rec, lam("i", nat, nat), zero,
                                 lam("i", nat, lam("ih", nat, "i")), value))
    step = lam("i", nat, lam("old", nat, app(first(e.app(aux, e.y)), value, zero)))
    actual = app(rec, lam("i", nat, nat), zero, step, subject)
    answer = lit((seed * pow(m, n, p)) % p + offset)
    e.decl("claim", translate(e, app(eq, nat, actual, answer)),
           translate(e, app(refl, nat, answer)), tag="thm")
    return e.bytes()


class Residues(TestCase):
    def test_certified(self):
        for m, n, p, seed in ((2, 9001, 2, 1), (4, 10001, 5, 3),
                              (7, 10**70, 3, 5), (3, 10000, 4, 8)):
            stream = sample(m, n, p, seed)
            code, info = decide(BytesIO(stream))
            self.assertEqual(code, 0, info)
            with patch("residue.reduce_periodic", return_value=None):
                self.assertEqual(decide(BytesIO(stream))[0], 2)
            wrong = sample(m, n, p, seed, offset=1)
            self.assertEqual(decide(BytesIO(wrong))[0], 2)

    def test_fail_closed(self):
        for alter in ("leaf", "tail", "fuel"):
            code, info = decide(BytesIO(sample(2, 9001, 3, alter=alter)))
            self.assertEqual(code, 2, info)

    def test_certification_limits(self):
        for mult, n, p in ((2, 8193, 1), (64, 8193, 16)):
            with self.subTest(mult=mult, p=p):
                self.assertEqual(decide(BytesIO(sample(mult, n, p)))[0], 0)
                self.assertEqual(decide(BytesIO(sample(mult, n, p, offset=1)))[0], 2)
        for mult, n, p in ((65, 8193, 16), (2, 8193, 17), (2, 8192, 3)):
            with self.subTest(mult=mult, p=p, n=n):
                self.assertEqual(decide(BytesIO(sample(mult, n, p)))[0], 2)
