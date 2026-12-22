"""Small independent controls for the shared arena and component recursors."""
from io import BytesIO
import unittest
from unittest.mock import patch

from kernel import Budget, Pass, PassCache, _NormalLimit, check
from levels import regions
from stream import Decline, Reader, Reject
from sprigpi import decide
from test_sprigpi import Example
from test_families import install
from test_recursor import Block, app, pi, lam, bind, translate
from test_scope import suspended


def basket():
    b = Block("Wrapper")
    e = b.e
    b.spec.update(type=e.pi(e.type, e.type), numParams=1, hasProjections=True, hasEta=True)
    b.rec.update(numParams=1)
    params = [("T", e.type)]
    xs = [("x", "T")]
    obj = app(e.const(b.name), "T")
    mk = b.constructor("pack", params, xs, obj)
    prefix = params + [("M", pi("y", obj, b.out)),
                       ("step", bind(xs, app("M", app(e.const(mk), "T", "x"))))]
    b.rec["type"] = translate(e, bind(prefix + [("y", obj)], app("M", "y")))
    b.rule(0, bind(prefix + xs, app("step", "x"), lam))
    return install(b), b.name, mk


def crossing(depth, nested=False, variant="valid", reverse=False):
    """Starting at A.leaf, alternate A -> B -> A.

    The A branch maps a proposition P to (P -> P), and the B branch
    returns P unchanged. In the nested version B is Wrapper A.
    """
    if nested:
        e, other, pack = basket()
    else:
        e = Example()
        other = e.name("Right")
    first = e.name("Left")

    def child(i, s):
        return e.node("in", "str", {"pre": i, "str": s})

    ids = [first] if nested else [first, other]
    recs = [child(first, "rec"), child(first, "rec_1") if nested else child(other, "rec")]
    z, a = child(first, "zero"), child(first, "wrap")
    b = pack if nested else child(other, "wrap")
    u = e.name("w")
    level = e.level("param", u)
    result = e.expr("sort", level)
    A, B = e.const(first), e.const(other)
    L, R = e.const(a), e.const(b)
    Z = e.const(z)
    if nested:
        B, R = e.app(B, A), e.app(R, A)

    def intro(k, owner, order, typ, width):
        return dict(name=k, induct=owner, levelParams=[], isUnsafe=False, numParams=0,
                    numFields=width, cidx=order, type=typ)

    def spec(name, members):
        return dict(name=name, type=e.type, all=ids, numParams=0, numIndices=0,
                    levelParams=[], isRec=True, isUnsafe=False, hasEta=False, isK=False,
                    hasLargeElim=True, isImpredicative=False, hasProjections=False,
                    numNested=int(nested), ctors=members)

    types = [spec(first, [z, a])]
    ctors = [intro(z, first, 0, A, 0), intro(a, first, 1, e.pi(B, A), 1)]
    if not nested:
        types.append(spec(other, [b]))
        ctors.append(intro(b, other, 0, e.pi(A, B), 1))
    motives = [("M", pi("x", A, result)), ("N", pi("y", B, result))]
    l = bind([("x", B), ("h", app("N", "x"))], app("M", app(L, "x")))
    r = bind([("x", A), ("h", app("M", "x"))], app("N", app(R, "x")))
    prefix = motives + [("z", app("M", Z)), ("l", l), ("r", r)]
    args = [n for n, _ in prefix]

    def rule(ctor, name, dom, rec):
        rhs = bind(prefix, "z", lam)
        if dom is not None:
            call = app(e.const(recs[rec], level), *args, "x")
            rhs = bind(prefix + [("x", dom)], app(name, "x", call), lam)
        return dict(ctor=ctor, nfields=int(dom is not None), rhs=translate(e, rhs))

    left = [rule(z, None, None, None), rule(a, "l", B, 0 if variant == "call" else 1)]
    right = [rule(b, "r", A, 0)]
    records = []
    for i, (target, m, rs) in enumerate(((A, "M", left), (B, "N", right))):
        ty = translate(e, bind(prefix + [("q", target)], app(m, "q")))
        records.append(dict(name=recs[i], type=ty, all=ids, k=False, numIndices=0,
                            numMotives=2, numMinors=3, numParams=0, levelParams=[u],
                            isUnsafe=False, rules=rs))
    if variant == "clash":
        records[1]["name"] = recs[0]
    if variant == "alter":
        records[1]["type"] = records[0]["type"]
    if reverse:
        records.reverse()
    e.rows.append(dict(inductive=dict(types=types, ctors=ctors, recs=records)))

    q = e.pi(e.prop, e.x)
    step = lam("x", B, lam("p", e.prop, pi("z", "p", "p")))
    keep = lam("x", A, lam("p", e.prop, "p"))
    node = Z
    for i in range(depth):
        node = e.app((R, L)[i % 2], node)
    expr = app(e.const(recs[depth % 2], e.one), lam("x", A, e.prop), lam("x", B, e.prop),
               q, step, keep, node)
    result = translate(e, expr)
    target = q
    for _ in range(depth // 2 + int(variant == "mismatch")):
        target = e.pi(target, target)
    e.decl("test", e.pi(result, target), e.lam(result, e.x))
    return e


def arena_pair(widths=(144, 400), depth=126, wrong=False):
    """Two independent large normal forms sharing a short raw lambda.

    For each fresh proposition X, reduce (fun x => f^depth x) X.
    A balanced conjunction-like Pi tree forces all leaves to be checked.
    """
    from collections import deque
    e = Example()

    def assume(name, ty):
        symbol = e.name(name)
        e.rows.append({"axiom": dict(name=symbol, levelParams=[], type=ty, isUnsafe=False)})
        return e.const(symbol)

    step = assume("step", e.pi(e.prop, e.prop))
    groups = [[assume("p%d_%d" % (i, j), e.prop) for j in range(width)]
              for i, width in enumerate(widths)]
    value = e.x
    for _ in range(depth):
        value = e.app(step, value)
    f = e.lam(e.prop, value)
    for i, names in enumerate(groups):
        layer = deque(e.app(f, symbol) for symbol in names)
        while len(layer) > 1:
            layer.append(e.pi(layer.popleft(), layer.popleft()))
        a = layer[0]
        target = e.prop if wrong and i == len(groups) - 1 else a
        e.decl("identity" + str(i), e.pi(a, target), e.lam(a, e.x))
    return e


class RetainedNodes(unittest.TestCase):
    def test_large_following_small(self):
        raw = arena_pair().bytes()
        budget = Budget()
        check(Reader(), BytesIO(raw), budget)
        self.assertEqual(budget.peak_nodes, 65_536)
        uncached = Budget()
        with patch.object(PassCache, "keep", lambda self, region: None):
            check(Reader(), BytesIO(raw), uncached)
        self.assertLess(uncached.peak_nodes, budget.peak_nodes)
        self.assertEqual(uncached.declarations, budget.declarations)
        self.assertEqual(uncached.regions, budget.regions)
        self.assertGreater(budget.steps, uncached.steps)
        code, msg = decide(BytesIO(raw), limit=budget.steps - 1)
        self.assertEqual(code, 2, msg)
        self.assertIn("work budget", msg)

    def test_wrong_target_after_retry(self):
        raw = arena_pair(wrong=True).bytes()
        code, msg = decide(BytesIO(raw))
        self.assertEqual(code, 1, msg)
        with patch.object(PassCache, "keep", lambda self, region: None):
            self.assertEqual(decide(BytesIO(raw)), (code, msg))

    def test_restore_exact_guard_pair(self):
        zero, values = next(regions(0))
        for k, app in ((False, False), (True, False), (False, True), (True, True)):
            reader, known, budget, cache = Reader(), {}, Budget(), PassCache()
            old = Pass(reader, known, budget, zero)
            cache.keep(old)
            budget.pending_k, budget.pending_application = k, app
            seen = []

            def attempt(region, decl, assignment):
                seen.append((region, budget.pending_k, budget.pending_application, budget.steps))
                budget.tick()
                if region is old:
                    budget.pending_k = budget.pending_application = True
                    raise _NormalLimit("normal term budget")

            with patch.object(Pass, "check", attempt):
                fresh = cache.checked(reader, known, budget, zero, None, values)
            self.assertIsNot(fresh, old)
            self.assertEqual(seen, [(old, k, app, 0), (fresh, k, app, 1)])
            self.assertEqual(budget.steps, 2)

    def test_no_unrelated_or_repeated_retries(self):
        zero, values = next(regions(0))
        for reuse in (False, True):
            for error in [Reject("typing"), Decline("work budget"),
                          Decline("normal term budget"), _NormalLimit("normal term budget")]:
                reader, known, budget, cache = Reader(), {}, Budget(), PassCache()
                if reuse:
                    cache.keep(Pass(reader, known, budget, zero))
                with patch.object(Pass, "check", side_effect=error) as check_one:
                    with self.assertRaises(type(error)):
                        cache.checked(reader, known, budget, zero, None, values)
                    self.assertEqual(check_one.call_count, 2 if reuse and isinstance(error, _NormalLimit) else 1)
                    self.assertEqual(cache.slots, {})


class Shared(unittest.TestCase):
    def test_interleaved_children(self):
        for nested in (False, True):
            for depth in (0, 1, 2, 3, 7, 10):
                for variant, expected in (("valid", 0), ("mismatch", 1)):
                    e = crossing(depth, nested, variant, depth % 3 == 0)
                    code, msg = decide(BytesIO(e.bytes()))
                    self.assertEqual(code, expected, (nested, depth, msg))

    def test_no_unverified_motive_or_rule(self):
        for nested in (False, True):
            for variant, expected in (("alter", 2), ("call", 2), ("clash", 1)):
                e = crossing(3, nested, variant, reverse=True)
                code, msg = decide(BytesIO(e.bytes()))
                self.assertEqual(code, expected, (nested, variant, msg))

    def test_cache_keeps_completed_derivations(self):
        e = Example()
        ty = e.pi(e.prop, e.prop)
        body = e.lam(e.prop, e.x)
        for i in range(128):
            e.decl("id"+str(i), ty, body)
        shared, plain = Budget(), Budget()
        check(Reader(), BytesIO(e.bytes()), shared)
        with patch.object(PassCache, "keep", lambda self, region: None):
            check(Reader(), BytesIO(e.bytes()), plain)
        self.assertLess(shared.steps, plain.steps)
        self.assertEqual(shared.declarations, plain.declarations)

    def test_replayed_pending_guard(self):
        e, body, good, bad = suspended()
        alias = e.decl("alias", good, body)
        for i in range(5):
            e.decl("id"+str(i), e.type, e.prop)
        e.decl("unsure", bad, e.const(alias))
        code, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(code, 2, msg)
        self.assertIn("unresolved reflexive", msg)

    def test_zero_and_positive_regions(self):
        e = Example()
        u = e.name("level")
        sort = e.expr("sort", e.level("param", u))
        e.decl("id", e.pi(sort, sort), e.lam(sort, e.x), [u])
        e.decl("tooSmall", e.type, sort, [u])
        code, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(code, 1, msg)

    def test_previous_stream_cannot_authorize_constant(self):
        a = Example()
        known = a.decl("name", a.type, a.prop)
        a.decl("test", a.type, a.const(known))
        self.assertEqual(decide(BytesIO(a.bytes()))[0], 0)
        b = Example()
        b.decl("test", b.type, b.const(b.name("name")))
        self.assertEqual(decide(BytesIO(b.bytes()))[0], 1)

