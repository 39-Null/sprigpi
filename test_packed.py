"""Independent lane, binder and universe-scope controls."""
from io import BytesIO
import random
import unittest
from unittest.mock import patch

from kernel import Budget, Pass, PassCache, check
from levels import Columns, Level, Spectrum, regions, simultaneous
from sprigpi import decide
from stream import Reader, Reject
from test_recursor import Block, app, bind, lam, pi, translate
from test_families import install
from test_share import crossing
from test_sprigpi import Example


def variables(e, width, prefix="u"):
    names = [e.name(prefix + str(j)) for j in range(width)]
    return names, [e.level("param", key) for key in names]


def maximum(e, us):
    out = 0
    for u in us:
        out = e.level("max", [u, out])
    return out


def two_cases(width, *, large=True, mode="normal"):
    """Two nullary constructors, with separate family and recursor names."""
    b = Block("Pick", large=large)
    e = b.e
    names, us = variables(e, width)
    rec_names, vs = variables(e, width, "rec")
    value = maximum(e, us)
    if mode != "sometimes_prop" and large:
        value = e.level("succ", value)
    b.spec.update(type=e.expr("sort", value), levelParams=names)
    if mode == "impred":
        b.spec.update(isImpredicative=True)
    b.rec["levelParams"] = b.rec["levelParams"] + rec_names
    obj = e.const(b.name, *us)
    other = e.const(b.name, *us[::-1]) if mode == "swap" else obj
    left = b.constructor("left", [], [], obj)
    right = b.constructor("right", [], [], other)
    target = e.const(b.name, *vs)
    l = e.const(left, *vs)
    r = e.const(right, *vs)
    prefix = [("M", pi("x", target, b.out)), ("a", app("M", l)), ("b", app("M", r))]
    b.rec["type"] = translate(e, bind(prefix + [("x", target)], app("M", "x")))
    if large:
        b.rule(0, bind(prefix, "a", lam))
        b.rule(1, bind(prefix, "b", lam))
    if mode == "duplicate":
        b.rec["levelParams"][-1] = b.rec["levelParams"][-2]
    if mode == "missing":
        b.rec["levelParams"].pop()
    return install(b)

def single_lane(width, slot=None):
    # max(u, rest) differs from imax(u, rest) exactly when u > 0
    # and all other coordinates vanish. No finite sampling is needed.
    e = Example()
    params, us = variables(e, width)
    if slot is None:
        target = maximum(e, us[::-1])
    else:
        rest = maximum(e, us[:slot] + us[slot+1:])
        target = e.level("imax", [us[slot], rest])
    src = e.expr("sort", maximum(e, us))
    dst = e.expr("sort", target)
    e.decl("identity", e.pi(src, dst), e.lam(src, e.x), params)
    return e


def rotating(width, wrong=None):
    e = Example()
    names, us = variables(e, width)
    sorts = [e.expr("sort", u) for u in us]
    first = sorts[0]
    source = e.decl("first", e.pi(first, first), e.lam(first, e.x), names.copy())
    for j in range(width + 1):
        k = j % width
        actual = us[k:] + us[:k]
        expected = sorts[k]
        if j == width:
            if wrong == "short":
                actual.pop()
            elif wrong == "long":
                actual.append(us[0])
            elif wrong == "swap":
                actual.reverse()
            elif wrong == "duplicate":
                names[-1] = names[0]
        e.decl("use" + str(j), e.pi(expected, expected), e.const(source, *actual), names.copy())
    return e


def scalar_replay(e):
    """An ordinary single declaration, independently replayed in every region."""
    r = Reader()
    decl, = r.read(BytesIO(e.bytes()))
    bad = []
    for i, (zero, us) in enumerate(regions(len(decl.params))):
        checker = Pass(r, {}, Budget(), zero)
        try:
            checker.check(decl, us)
        except Reject:
            bad.append(i)
    return bad


def algebra(seed, width, count):
    """Compare every component to the original scalar level operations."""
    rng = random.Random(seed)
    zero, pv = simultaneous(width)
    ground = list(regions(width))
    pool = [(zero, tuple(pair[0] for pair in ground))]
    pool += [(p, tuple(us[j] for _, us in ground)) for j, p in enumerate(pv)]
    operations = {"succ":0, "join":0, "imax":0}
    for j in range(count):
        x, a = rng.choice(pool)
        y, b = rng.choice(pool)
        op = rng.choice(tuple(operations))
        operations[op] += 1
        if op == "succ":
            p, expected = x.succ(), tuple(v.succ() for v in a)
        else:
            p = getattr(x, op)(y)
            expected = tuple(getattr(v, op)(w) for v, w in zip(a, b, strict=True))
        if (p.parts != expected or p.size != 1 << width or
                p.zero != all(v.zero for v in expected) or
                p.may_zero != any(v.zero for v in expected)):
            raise AssertionError((seed, width, j, op))
        pool.append((p,expected))
    return operations


def packed(rows):
    """Build canonical lane values independently via byte serialization."""
    width = len(rows[0].offsets)
    def column(seq):
        return int.from_bytes(b"".join(v.to_bytes(4,"little") for v in seq), "little")
    return Columns(column(x.floor for x in rows),
                   tuple(column(x.offsets[j] for x in rows) for j in range(width)))

class Packed(unittest.TestCase):
    def test_all_lanes_and_operations(self):
        for width in range(9):
            zero, vals = simultaneous(width)
            self.assertIsInstance(zero, Columns if width>=4 else Spectrum)
            self.assertEqual(zero.size, 1 << width)
            self.assertTrue(zero.zero and zero.may_zero)
            for j, v in enumerate(vals):
                self.assertTrue(v.may_zero and not v.zero)
                for i, part in enumerate(v.parts):
                    active = int(bool(i & (1 << (width-1-j))))
                    self.assertEqual(part.floor,0)
                    self.assertEqual(part.offsets,tuple(active if j == k else 0 for k in range(width)))
            algebra(7712+width, width, 64)

    def test_maximum_and_no_cross_lane_carry(self):
        top = (1<<31)-1
        for n in range(4,9):
            rows = [Level(0,(0,)*n) for _ in range(1<<n)]
            for i in range(len(rows)):
                if i%4==1:
                    rows[i]=Level(top-1,(0,)*n)
                elif i%4==2:
                    rows[i]=Level(0,(top-1,)+(0,)*(n-1))
                elif i%4==3:
                    rows[i]=Level(top-1,(top-2,)+(0,)*(n-1))
            a=packed(rows)
            self.assertEqual(a.parts,tuple(rows))
            b=a.succ()
            self.assertEqual(b.parts,tuple(x.succ() for x in rows))
            c=packed(b.parts[::-1])
            for op in ("join","imax"):
                value=getattr(b, op)(c)
                want=tuple(getattr(x,op)(y) for x,y in zip(b.parts,c.parts,strict=True))
                self.assertEqual(value.parts,want)
            for i in (0,1,len(rows)//2,len(rows)-1):
                for field in (-1,0,n-1):
                    parts=rows.copy()
                    parts[i]=Level(top if field==-1 else 0,
                                   tuple(top if k==field else 0 for k in range(n)))
                    val=packed(parts)
                    with self.assertRaises(ValueError):
                        val.succ()
                    self.assertEqual(val.parts,tuple(parts))

    def test_width_and_cache_separation(self):
        with self.assertRaises(ValueError):
            simultaneous(9)
        with self.assertRaises(ValueError):
            simultaneous(-1)
        scopes=[simultaneous(n)[0] for n in (8,4,5,6,7)]
        self.assertEqual(len(set(scopes)),len(scopes))
        for op in ("join","imax"):
            with self.assertRaises(ValueError):
                getattr(scopes[0],op)(scopes[1])
        cache=PassCache()
        for zero in scopes:
            region=Pass(Reader(),{},Budget(),zero)
            cache.keep(region)
            self.assertIs(cache.slots[zero],region)
            self.assertLessEqual(len(cache.slots),3)
            self.assertTrue(all(k==v.zero for k,v in cache.slots.items()))

    def test_each_single_bad_lane(self):
        for width in range(4,9):
            for slot in [None,0,width//2,width-1]:
                e=single_lane(width, slot)
                failed=scalar_replay(e)
                expected=[] if slot is None else [1 << (width-1-slot)]
                self.assertEqual(failed,expected)
                code,msg=decide(BytesIO(e.bytes()))
                self.assertEqual(code,int(bool(failed)),msg)

    def test_instantiation_arity_duplicate_and_rotation(self):
        for width in range(4,9):
            for wrong in (None,"short","long","swap","duplicate"):
                raw=rotating(width,wrong).bytes()
                code,msg=decide(BytesIO(raw))
                self.assertEqual(code,int(wrong is not None),msg)
                with patch.object(PassCache,"keep",lambda *args: None):
                    self.assertEqual(decide(BytesIO(raw))[0],code)
        self.assertEqual(decide(BytesIO(single_lane(9).bytes()))[0],2)

    def test_possible_prop_and_family_flags(self):
        for width in range(4,9):
            for large in (False,True):
                e=two_cases(width,large=large)
                code,msg=decide(BytesIO(e.bytes()))
                if width+int(large)>8:
                    self.assertEqual(code,2,msg)
                else:
                    self.assertEqual(code,0,msg)
                    self.assertIn(str((1<<width)+(1<<(width+int(large))))+" regions",msg)
            if width <= 7:
                for mode in ("sometimes_prop","impred","swap","duplicate","missing"):
                    code,msg=decide(BytesIO(two_cases(width,mode=mode).bytes()))
                    self.assertEqual(code,1,(width,mode,msg))

    def test_mutual_scope_is_conservative(self):
        self.assertEqual(decide(BytesIO(crossing(3).bytes()))[0],0)
        for width in (4,6,8,9):
            e=crossing(3)
            row=next(i for i,x in enumerate(e.rows) if "inductive" in x)
            group=e.rows[row]["inductive"]
            e.rows=e.rows[:row]
            names=[x["in"] for x in e.rows if "in" in x]
            e.next["in"]=len(names)+1
            while len(names)<width:
                names.append(e.name("fresh"+str(len(names))))
            e.rows.append({"inductive":group})
            names=names[:width]
            for d in group["types"]+group["ctors"]:
                d["levelParams"]=names
            code,msg=decide(BytesIO(e.bytes()))
            self.assertEqual(code,2,msg)

