"""Ordinary independently generated inductive declarations for recursor checking."""
import json
import unittest

from recursor import validate_recursor
from stream import Reader, Reject, Decline
from test_conversion import app, lam, pi, translate
from test_sprigpi import Example


def bind(binders, term, kind=pi):
    for name, ty in reversed(binders):
        term = kind(name, ty, term)
    return term


class Block:
    """Assemble named signatures and then decode their nodes with the real reader."""
    def __init__(self, title, *, large=True, k=False, version="3.2.0"):
        self.e = e = Example(version)
        self.version = version
        self.name = e.name(title)
        self.rec_name = self.child("rec")
        self.motive = e.name("w")
        self.w = e.level("param", self.motive)
        self.out = e.expr("sort", self.w) if large else e.prop
        self.spec = dict(name=self.name, numParams=0, numIndices=0, numNested=0,
                         isRec=False, all=[self.name], levelParams=[], ctors=[], isUnsafe=False)
        if version == "3.2.0":
            self.spec.update(hasLargeElim=large, isK=k, isImpredicative=False,
                             hasProjections=False, hasEta=False)
        self.ctors = []
        self.rec = dict(all=[self.name], isUnsafe=False, k=k, name=self.rec_name,
                        numParams=0, numIndices=0, numMotives=1, numMinors=0,
                        levelParams=[self.motive] if large else [], rules=[])

    def child(self, name):
        return self.e.node("in", "str", {"pre": self.name, "str": name})

    def constructor(self, name, domains, fields, result):
        i = self.child(name)
        self.ctors.append(dict(name=i, induct=self.name, numParams=len(domains),
                               cidx=len(self.ctors), isUnsafe=False, numFields=len(fields),
                               levelParams=self.spec["levelParams"],
                               type=translate(self.e, bind(domains + fields, result))))
        self.spec["ctors"].append(i)
        self.rec["numMinors"] += 1
        return i

    def rule(self, i, value):
        ctor = self.ctors[i]
        self.rec["rules"].append(dict(ctor=ctor["name"], nfields=ctor["numFields"],
                                      rhs=translate(self.e, value)))

    def check(self):
        r = Reader()
        r.version = self.version
        for line in self.e.bytes().splitlines()[1:]:
            obj = json.loads(line)
            if "in" in obj:
                obj.pop("in")
                r.add_name(*next(iter(obj.items())))
            elif "il" in obj:
                obj.pop("il")
                r.levels.append(r.level(*next(iter(obj.items()))))
            else:
                obj.pop("ie")
                r.exprs.append(r.expr(*next(iter(obj.items()))))
        return validate_recursor(r, self.spec, self.ctors, self.rec)


def choice(*, large=True, version="3.2.0"):
    b = Block("Direction", large=large, version=version)
    e = b.e
    b.spec["type"] = e.type
    t = e.const(b.name)
    l = e.const(b.constructor("left", [], [], t))
    r = e.const(b.constructor("right", [], [], t))
    prefix = [("m", pi("x", t, b.out)), ("left", app("m", l)), ("right", app("m", r))]
    b.rec["type"] = translate(e, bind(prefix + [("dir", t)], app("m", "dir")))
    if large:
        b.rule(0, bind(prefix, "left", lam))
        b.rule(1, bind(prefix, "right", lam))
    return b


def relation(large):
    b = Block("At", large=large, k=large)
    e = b.e
    u = e.name("u")
    a = e.level("param", u)
    params = [("T", e.expr("sort", a)), ("base", "T")]
    b.spec.update(numParams=2, levelParams=[u], numIndices=1,
                  type=translate(e, bind(params + [("index", "T")], e.prop)))
    t = app(e.const(b.name, a), "T", "base")
    refl = b.constructor("here", params, [], app(t, "base"))
    b.rec.update(numParams=2, numIndices=1, levelParams=b.rec["levelParams"] + [u])
    conclusion = app("m", "base", app(e.const(refl, a), "T", "base"))
    major = [("index", "T"), ("y", app(t, "index"))]
    prefix = params + [("m", bind(major, b.out)), ("here", conclusion)]
    b.rec["type"] = translate(e, bind(prefix + major, app("m", "index", "y")))
    if large:
        b.rule(0, bind(prefix, "here", lam))
    return b


class Recursor(unittest.TestCase):
    def test_two_minors_and_optional_rules(self):
        for large in (False, True):
            with self.subTest(large=large):
                self.assertIsNone(choice(large=large).check())

    def test_legacy_positive_sort(self):
        self.assertIsNone(choice(version="3.1.0").check())

    def test_index_bound_twice_for_motive_and_major(self):
        for large in (False, True):
            with self.subTest(large=large):
                self.assertIsNone(relation(large).check())

    def test_renamed_universe_and_dependent_fields(self):
        b = Block("Total")
        e = b.e
        u, v = e.name("input"), e.name("renamed")
        i, j = e.level("param", u), e.level("param", v)
        b.spec.update(numParams=2, levelParams=[u])
        b.rec.update(numParams=2, levelParams=[b.motive, v])

        def parameters(level):
            sort = e.expr("sort", e.level("succ", level))
            return [("A", sort), ("B", pi("x", "A", sort))]

        params = parameters(i)
        b.spec["type"] = translate(e, bind(params, params[0][1]))
        fields = [("x", "A"), ("y", app("B", "x"))]
        mk = b.constructor("pair", params, fields, app(e.const(b.name, i), "A", "B"))
        t = app(e.const(b.name, j), "A", "B")
        result = app("m", app(e.const(mk, j), "A", "B", "x", "y"))
        prefix = parameters(j) + [("m", pi("t", t, b.out)), ("pair", bind(fields, result))]
        b.rec["type"] = translate(e, bind(prefix + [("z", t)], app("m", "z")))
        b.rule(0, bind(prefix + fields, app("pair", "x", "y"), lam))
        self.assertIsNone(b.check())

    def test_recursive_call_per_direct_field(self):
        b = Block("Fork")
        e = b.e
        b.spec.update(type=e.type, isRec=True)
        t = e.const(b.name)
        leaf = e.const(b.constructor("leaf", [], [], t))
        pair = [("l", t), ("r", t)]
        branch = e.const(b.constructor("branch", [], pair, t))
        hypotheses = [("i", app("m", "l")), ("j", app("m", "r"))]
        step = bind(pair + hypotheses, app("m", app(branch, "l", "r")))
        prefix = [("m", pi("x", t, b.out)), ("z", app("m", leaf)), ("s", step)]
        b.rec["type"] = translate(e, bind(prefix + [("x", t)], app("m", "x")))
        rec = app(e.const(b.rec_name, b.w), "m", "z", "s")
        b.rule(0, bind(prefix, "z", lam))
        b.rule(1, bind(prefix + pair, app("s", "l", "r", app(rec, "l"), app(rec, "r")), lam))
        self.assertIsNone(b.check())
        swapped = app("s", "l", "r", app(rec, "r"), app(rec, "l"))
        b.rec["rules"][1]["rhs"] = translate(e, bind(prefix + pair, swapped, lam))
        with self.assertRaises(Decline):
            b.check()

    def test_rules_must_agree_with_elimination(self):
        b = choice(large=False)
        b.rec["rules"] = choice().rec["rules"]
        with self.assertRaisesRegex(Reject, "reduction count"):
            b.check()
        b = choice()
        b.rec["rules"].pop()
        with self.assertRaisesRegex(Reject, "reduction count"):
            b.check()

    def test_rule_headers_and_motive_arity(self):
        for change in ("ctor", "nfields", "k", "numMotives", "numMinors", "numIndices", "levelParams"):
            with self.subTest(change=change):
                b = choice()
                if change == "ctor":
                    b.rec["rules"][0][change] = b.ctors[1]["name"]
                elif change == "nfields":
                    b.rec["rules"][0][change] = 1
                elif change == "k":
                    b.rec[change] = True
                elif change == "levelParams":
                    b.rec[change] = []
                else:
                    b.rec[change] += 1
                with self.assertRaises(Reject):
                    b.check()

    def test_different_rule_or_signature_is_not_trusted(self):
        b = choice()
        b.rec["rules"][0]["rhs"] = b.rec["rules"][1]["rhs"]
        with self.assertRaisesRegex(Decline, "reduction"):
            b.check()
        b = relation(True)
        b.rec["type"] = b.spec["type"]
        with self.assertRaisesRegex(Decline, "signature"):
            b.check()

    def test_decline_outside_fragment(self):
        b = relation(True)
        b.spec["numIndices"] = 2
        with self.assertRaises(Decline):
            b.check()


if __name__ == "__main__":
    unittest.main()
