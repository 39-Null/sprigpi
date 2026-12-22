"""Wide nonrecursive records, dependent fields and malformed eliminators."""
from io import BytesIO
import unittest

from kernel import Pass
from sprigpi import decide
from test_families import install
from test_recursor import Block, app, bind, lam, pi, translate


def record(width, mode="valid", origin=0, param=False):
    """A : Prop |- { p0 ... pn : Prop, evidence : p[origin] }.

    A negative origin selects the external parameter A instead. Use only
    ordinary synthesized declarations. The projection under a lambda is a
    neutral expression so the checker cannot simply reduce a constructor.
    """
    assert width >= 3 and -int(param) <= origin < width - 1
    b = Block("Many")
    e = b.e
    params = [("A", e.prop)] if param else []
    prefix = ["A"] if param else []
    target = app(e.const(b.name), *prefix)
    b.spec.update(type=translate(e, bind(params, e.type)), hasEta=True,
                  hasProjections=True, numParams=len(params))
    b.rec.update(numParams=len(params))
    source = "A" if origin == -1 else "p" + str(origin)
    fields = [("p"+str(k), e.prop) for k in range(width-1)] + [("evidence", source)]
    ctor = e.const(b.constructor("mk", params, fields, target))
    names = [k for k, _ in fields]
    prefix_terms = params + [("m", pi("x", target, b.out)),
                             ("wrap", bind(fields, app("m", app(ctor, *prefix, *names))))]
    b.rec["type"] = translate(e, bind(prefix_terms + [("major", target)], app("m", "major")))
    if mode == "forged":
        names[0], names[1] = names[1], names[0]
    b.rule(0, bind(prefix_terms + fields, app("wrap", *names), lam))
    if mode == "arity":
        b.rec["rules"][0]["nfields"] -= 1
    if mode == "index":
        b.ctors[0]["cidx"] = 1
    if mode == "flags":
        b.spec["isK"] = True
    if mode == "recursive":
        b.spec["isRec"] = True
    install(b)

    # Interpret the optional family parameter as an opaque proposition.
    ty = e.const(b.name)
    if param:
        i = e.name("Parameter")
        e.rows.append({"axiom":dict(name=i, type=e.prop, levelParams=[], isUnsafe=False)})
        outer = e.const(i)
        ty = e.app(ty, outer)

    def proj(i):
        return e.expr("proj", dict(typeName=b.name, idx=i, struct=e.x))

    goal = outer if origin == -1 else proj(origin)
    if mode == "swap":
        goal = proj((origin + 1) % (width-1))
    elif mode == "sort":
        goal = e.prop
    body = proj(width if mode == "range" else width-1)
    e.decl("observe", e.pi(ty, goal), e.lam(ty, body))
    return e.bytes()


class WideRecordTests(unittest.TestCase):
    def test_dependent(self):
        for width, origin, param in [(95, 0, False), (96, 94, False), (97, 1, True),
                                     (127, 7, True), (130, 0, False), (143, 141, True),
                                     (204, 0, True), (233, -1, True), (254, 0, False)]:
            code, message = decide(BytesIO(record(width, origin=origin, param=param)))
            self.assertEqual(code, 0, message)
            self.assertEqual(Pass.context_limit, 96)

    def test_reject(self):
        for mode in ("arity", "index", "sort", "range", "flags"):
            with self.subTest(mode=mode):
                code, message = decide(BytesIO(record(120, mode, 117)))
                self.assertEqual(code, 1, message)

    def test_no_acceptance(self):
        for mode in ("swap", "forged"):
            for origin in (0, 102):
                code, message = decide(BytesIO(record(161, mode, origin)))
                self.assertIn(code, (1, 2), message)
                self.assertNotIn("budget", message)

    def test_depth_and_work_limits(self):
        for wire, limit in ((record(255), None), (record(114, "recursive"), None),
                            (record(114), 2000)):
            code, message = decide(BytesIO(wire), limit)
            self.assertEqual(code, 2, message)
            self.assertIn("budget", message)
