"""Checked, universe-independent projections onto a single sort argument."""
from io import BytesIO
from itertools import product
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

from kernel import Budget, _replay_identity, check
from stream import Declaration, Decline, Reader
from sprigpi import decide
from test_sprigpi import Example


def sample(variant='id', width=3):
    e = Example()
    names = [e.name('u'+str(i)) for i in range(width)]
    params = [e.level('param', x) for x in names]
    ty = e.pi(e.prop, e.prop)
    yes = e.pi(e.prop, e.pi(e.x, e.y))
    no = e.pi(e.prop, e.x)
    proof = e.lam(e.prop, e.lam(e.x, e.x))
    body = e.let(e.prop, e.x, e.app(e.lam(e.prop, e.y), no))
    if variant == 'capture':
        body = e.let(e.prop, e.x, e.app(e.lam(e.prop, e.x), no))
    if variant == 'bad':
        body = e.app(e.lam(e.prop, e.y), e.type)
    name = e.decl('start', ty, e.lam(e.prop, body), names,
                  'opaque' if variant == 'opaque' else 'def')
    for i in range(width):
        x = e.x
        for level in [e.one, 0, e.level('succ', e.one)]:
            levels = [level] + params[i+1:]
            if variant == 'arity' and i == 0:
                levels.append(0)
            x = e.app(e.const(name, *levels), x)
        name = e.decl('layer'+str(i), ty, e.lam(e.prop, x), names[i+1:])
    goal = e.app(e.const(name), no if variant == 'false' else yes)
    e.decl('fact', goal, proof, tag='thm')
    return e.bytes()


def surface(body):
    exprs = [('sort', 0), ('forallE', 0, 0)] + body
    exprs.append(('lam', 0, len(exprs)-1))
    return (SimpleNamespace(exprs=exprs, replay_identities={('id',): 1}),
            Declaration('def', ('d',), (('u',),), 1, len(exprs)-1))


class ReplayIdentity(TestCase):
    def test_type_checked_before_publication(self):
        r = Reader()
        check(r, BytesIO(sample()), Budget())
        self.assertEqual(r.replay_identities, {('start',): 3, ('layer0',): 2, ('layer1',): 1})
        self.assertFalse(r.sort_identities)
        self.assertFalse(Reader().replay_identities)

    def test_independent_cascade(self):
        data = sample(width=5)
        self.assertEqual(decide(BytesIO(data), 3000)[0], 0)
        with patch('kernel._replay_identity', return_value=False):
            self.assertEqual(decide(BytesIO(data), 3000)[0], 2)
            self.assertEqual(decide(BytesIO(data))[0], 0)

    def test_negative_variants(self):
        for variant in ['bad', 'arity', 'capture', 'false', 'opaque']:
            data = sample(variant)
            code = decide(BytesIO(data))[0]
            with self.subTest(variant=variant), patch('kernel._replay_identity', return_value=False):
                self.assertNotEqual(code, 0)
                self.assertEqual(code, decide(BytesIO(data))[0])

    def test_sort_substitution(self):
        e = Example()
        p = e.name('u')
        s = e.expr('sort', e.level('param', p))
        name = e.decl('generic', e.pi(s, s), e.lam(s, e.x), [p])
        e.decl('low', e.pi(e.prop, e.prop), e.const(name, 0))
        e.decl('high', e.pi(e.type, e.type), e.const(name, e.one))
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 0)
        e.decl('mixed', e.pi(e.prop, e.prop), e.const(name, e.one))
        self.assertEqual(decide(BytesIO(e.bytes()))[0], 1)

    def test_environment_capture(self):
        # let y := variable in ((fun z => (fun w => slot) y) arg)
        # four cases for arg, four possible slots. Distinguish closed
        # sorts from an unresolved variable by syntax, never by proof equality.
        for actual, slot in product(range(4), repeat=2):
            r,d = surface([('bvar', 0), ('bvar', 1), ('bvar', slot),
                           ('lam', 0, 4), ('app', 5, 3), ('lam', 0, 6),
                           ('app', 7, actual), ('letE', 0, 2, 8)])
            self.assertEqual(_replay_identity(r,d,Budget()), slot != 1 or actual in (2,3))

    def test_neutral_and_pending_spine(self):
        for terms in [[('bvar', 1)], [('bvar', 0), ('app', 2, 0)],
                      [('bvar', 0), ('lam', 0, 2)], [('const', ('id',), (0,))]]:
            self.assertFalse(_replay_identity(*surface(terms), Budget()))

    def test_known_constant_arity(self):
        for name, levels in [(('id',), (0,)), (('id',), ()), (('other',), (0,))]:
            r,d = surface([('bvar', 0), ('const', name, levels), ('app', 3, 2)])
            self.assertEqual(_replay_identity(r,d,Budget()), name == ('id',) and len(levels) == 1)

    def test_fuel_spent_and_cap(self):
        # One visit for the final bvar, two per application.
        for n in (31, 32):
            r,d = surface([('bvar',0), ('const', ('id',), (0,))]
                          + [('app',3,i+3 if i else 2) for i in range(n)])
            b = Budget(64)
            self.assertEqual(_replay_identity(r,d,b), n == 31)
            self.assertEqual(b.steps, min(64,2*n+1))
            with self.assertRaises(Decline):
                _replay_identity(r,d,Budget(20))
