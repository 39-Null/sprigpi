"""Build independent typed, dependent pairs and powers from ordinary wire records."""
from io import BytesIO
from unittest import TestCase
from unittest.mock import patch

import folds
from kernel import Budget
from sprigpi import decide
from test_families import install
from test_literals_indices import numbers
from test_recursor import Block, app, bind, lam, pi, translate


def attached(e, title, k=False):
    b = Block(title, k=k)
    b.e = e
    b.name = e.name(title)
    b.rec_name = b.child("rec")
    b.motive = e.name("motiveLevel" + title)
    b.w = e.level("param", b.motive)
    b.out = e.expr("sort", b.w)
    b.spec.update(name=b.name, all=[b.name])
    b.rec.update(name=b.rec_name, all=[b.name], levelParams=[b.motive])
    return b


def equality(e):
    b = attached(e, "Eq", True)
    u = e.name("eu")
    level = e.level("param", u)
    args = [("A", e.expr("sort", level)), ("a", "A")]
    b.spec.update(levelParams=[u], numParams=2, numIndices=1,
                  type=translate(e, bind(args+[("b","A")], e.prop)))
    rel = app(e.const(b.name,level), "A", "a")
    ctor = b.constructor("equal", args, [], app(rel, "a"))
    b.rec.update(numParams=2, numIndices=1, levelParams=[b.motive,u])
    obj = [("b","A"), ("h",app(rel,"b"))]
    prefix = args + [("m",bind(obj,b.out)),
                     ("ok",app("m","a",app(e.const(ctor,level),"A","a")))]
    b.rec["type"] = translate(e, bind(prefix+obj,app("m","b","h")))
    b.rule(0, bind(prefix,"ok",lam))
    install(b)
    return e.const(b.name,e.one), e.const(ctor,e.one)


def pair(e):
    b = attached(e,"TwoCells")
    u, v = e.name("u2"), e.name("v2")
    i, j = e.level("param",u), e.level("param",v)
    args = [("A",e.expr("sort",i)),("B",e.expr("sort",j))]
    level = e.level("max", [i,j])
    b.spec.update(levelParams=[u,v], numParams=2, hasProjections=True, hasEta=True,
                  type=translate(e,bind(args,e.expr("sort",level))))
    both = app(e.const(b.name,i,j),"A","B")
    fields = [("x","A"),("y","B")]
    ctor = b.constructor("assemble",args,fields,both)
    b.rec.update(numParams=2,levelParams=[b.motive,u,v])
    point = app(e.const(ctor,i,j),"A","B","x","y")
    prefix = args + [("m",pi("p",both,b.out)),("ok",bind(fields,app("m",point)))]
    b.rec["type"] = translate(e,bind(prefix+[("p",both)],app("m","p")))
    b.rule(0, bind(prefix+fields,app("ok","x","y"),lam))
    install(b)
    return b.name,e.const(b.name,e.one,e.one),e.const(ctor,e.one,e.one)


def generate(n, factor=2, seed=1, *, reverse=False, alter=None):
    family, t, zero, succ = numbers()
    e = install(family)
    eq, refl = equality(e)
    name, record, mk = pair(e)
    rec = e.const(family.rec_name,e.one)
    type_rec = e.const(family.rec_name,e.level("succ",e.one))
    def first(x):
        return e.expr("proj",dict(typeName=name,idx=0,struct=x))
    def fold(field, start, update):
        history = app(type_rec,lam("n",t,e.type),t,
                      lam("n",t,lam("prev",e.type,app(record,field,"prev"))))
        def frame(n):
            return app(record,field,app(history,n))
        start_cell = app(mk,field,t,start,zero)
        step = lam("i",t,lam("old",frame("i"),app(mk,field,frame("i"),update,"old")))
        return translate(e,app(rec,lam("j",t,frame("j")),start_cell,step))
    inner = app(first(e.y),"arg" if alter!="input" else zero)
    nxt = inner if alter=="identity" else app(succ,inner)
    f = fold(pi("x",t,t),lam("arg",t,"arg" if alter!="initial" else zero),lam("arg",t,nxt))
    op = first(e.app(f,e.y if alter=="counter" else first(e.x)))
    val = zero
    for _ in range(factor):
        val = e.app(op,val)
    power = fold(t,e.expr("natVal",str(seed)),val)
    reduce = e.lam(t,first(e.app(power,e.x)))
    if alter=="extra_guard":
        result = first(e.app(power,e.expr("natVal",str(n))))
    else:
        result = e.app(reduce,e.expr("natVal",str(n)))
    left,right = (zero,result) if reverse else (result,zero)
    ty = translate(e,app(eq,t,left,right))
    proof = translate(e,app(refl,t,zero))
    e.decl("Claim",ty,proof,tag="thm")
    return e.bytes()


class PositiveTests(TestCase):
    def test_multiplication(self):
        for n,k,j in ((8194,1,17),(100000,2,1),(10**70,4,2)):
            for reverse in (True,False):
                code,text = decide(BytesIO(generate(n,k,j,reverse=reverse)))
                self.assertEqual(code,1,text)
                self.assertTrue(text.endswith("positive natural index differs from zero"),text)

    def test_boundary(self):
        code,text = decide(BytesIO(generate(8193,1,17)))
        self.assertEqual(code,2,text)
        self.assertTrue(text.endswith("structural depth budget"))

    def test_zero_seed(self):
        for factor in (1,2,4):
            self.assertIn(decide(BytesIO(generate(10**50,factor,0)))[0],(0,2))

    def test_zero_factor(self):
        self.assertEqual(decide(BytesIO(generate(10**50,0,2)))[0],0)

    def test_extra_guard(self):
        self.assertEqual(decide(BytesIO(generate(10**50,alter="extra_guard")))[0],2)

    def test_changed_step(self):
        for mode in ("initial", "input", "counter"):
            self.assertEqual(decide(BytesIO(generate(10**50, alter=mode)))[0], 2)
        # With the identity update, iterating it on zero gives zero.
        # Ordinary reduction agrees at small n. The projected fixed
        # point supplies the missing derivation at large n.
        for n in (1, 2, 3, 10**50):
            self.assertEqual(decide(BytesIO(generate(n, alter="identity")))[0], 0)
        with patch("folds.fixed_projection", return_value=None):
            self.assertEqual(decide(BytesIO(generate(10**50, alter="identity")))[0], 2)

    def test_small_plain(self):
        for n in (0,1,2):
            for k in (0,1,2):
                for j in (0,1):
                    verdict,info = decide(BytesIO(generate(n,k,j)))
                    self.assertEqual(verdict,int(j*k**n>0),info)

    def test_uncertified(self):
        with patch("folds.positive_index",return_value=False):
            self.assertEqual(decide(BytesIO(generate(10000)))[0],2)

    def test_prior_delays(self):
        b = Budget()
        token = object()
        b.pending_application=True
        b.delay(token,1)
        self.assertIsNone(b.delays)
        self.assertTrue(b.pending_application)
        b.pending_application=False
        b.delay(token,1)
        self.assertEqual(b.delays,((token,1),))
        b.pending_application=True
        self.assertIsNone(b.delays)
