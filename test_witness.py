"""Scope and induction examples written independently in named syntax."""
from io import BytesIO
import unittest
from test_recursor import Block, bind, pi, app, lam, translate
from test_families import install
from test_nested_function import family, constant
from sprigpi import decide


def carrier(e, title):
    c = Block(title, large=False)
    c.e = e
    c.name = e.name(title)
    c.rec_name = c.child("rec")
    u = e.name("u")
    v = e.level("param", u)
    params = [("X", e.expr("sort", v)), ("P", pi("x", "X", e.prop))]
    c.spec.update(name=c.name, all=[c.name], type=translate(e, bind(params,e.prop)),
                  isImpredicative=True, numParams=2, levelParams=[u])
    actual = app(e.const(c.name,v),"X","P")
    slots = [("x","X"), ("h",app("P","x"))]
    put = c.constructor("wrap",params,slots,actual)
    motive = ("m",pi("obj",actual,e.prop))
    case = ("put",bind(slots,app("m",app(e.const(put,v),"X","P","x","h"))))
    c.rec.update(name=c.rec_name, all=[c.name], numParams=2, levelParams=[u],
                 type=translate(e,bind(params+[motive,case,("obj",actual)],app("m","obj"))))
    install(c)
    return e.const(c.name,e.one), e.const(put,e.one)


def build(mode="", *, seed="Road", start=1, repeat=1, reversed_order=False, swapped=False):
    b = Block(seed,large=False)
    e = b.e
    e.fam = {}
    family(e,"Side"+seed,[("east",[]),("west",[])])
    i = constant(e,"Side"+seed)
    x,y = [constant(e,"Side"+seed+"."+label) for label in ("east","west")]
    if swapped:
        x,y = y,x
    E,put = carrier(e,"Witness"+seed)
    F = e.const(b.name)
    param = [("A",e.type)]
    b.spec.update(numNested=1,numParams=1,numIndices=1,isRec=True,isImpredicative=True,
                  type=translate(e,bind(param+[("n",i)],e.prop)))
    rel = app(F,"A")
    pred = lam("j",i,app(rel,"j"))
    field = app(E,i,pred)
    major = [("n",i),("h",app(rel,"n"))]
    prefix = param+[("m",bind(major,e.prop)),("w",pi("obj",field,e.prop))]
    for n in range(start):
        mk = e.const(b.constructor("seed"+str(n),param,[],app(rel,x)))
        if not n:
            first = mk
        prefix.append(("base"+str(n),app("m",x,app(mk,"A"))))
    for n in range(repeat):
        constructor = e.const(b.constructor("grow"+str(n),param,[("e",field)],app(rel,y)))
        ih = [("ih", app("w","e"))] if mode!="omit" else []
        prefix.append(("step"+str(n),bind([("e",field)]+ih,
                       app("m",y,app(constructor,"A","e")))))
    args = [("i",i),("p",app(pred,"i")),("hyp",app("m","i","p"))]
    if mode=="weak":
        args.pop()
    if mode=="capture":
        args[-1]=("hyp",app("m",x,"p"))
    prefix.append(("intro",bind(args,app("w",app(put,i,pred,"i","p")))))
    b.rec.update(numParams=1,numIndices=1,numMotives=2,numMinors=len(b.ctors)+1,
                 type=translate(e,bind(prefix+major,app("m","n","h"))))
    aux = dict(b.rec,numIndices=0,name=b.child("rec_1"),
               type=translate(e,bind(prefix+[("s",field)],app("w","s"))))
    if mode in ("numParams","numMotives","numMinors","numIndices"):
        aux[mode]+=1
    if mode=="k":
        aux["k"]=True
    if mode=="wrong":
        aux["type"]=b.rec["type"]
    if mode=="rule":
        aux["rules"]=[dict(ctor=b.ctors[0]["name"],nfields=0,rhs=e.prop)]
    if mode=="scope":
        aux["rules"]=[dict(ctor=b.ctors[0]["name"],nfields=0,
                           rhs=e.const(e.name("notExported")))]
    if mode=="rename":
        aux["name"]=b.child("rec_3")
    recs=[aux,b.rec] if reversed_order else [b.rec,aux]
    e.rows.append(dict(inductive=dict(types=[b.spec],ctors=b.ctors,recs=recs)))
    for n,r in enumerate(recs):
        e.decl("copy"+str(n),r["type"],e.const(r["name"]))
    good = app(first,"A")
    step = app(constructor,"A",app(put,i,pred,x,good))
    # No data-valued elimination. Only invoke constructors in a theorem.
    e.decl("proof",translate(e,bind(param,app(rel,x if mode=="false" else y))),
           translate(e,bind(param,step,lam)),tag="thm")
    return e.bytes()


class WitnessChecks(unittest.TestCase):
    def test_polymorphic_existence(self):
        self.assertEqual(decide(BytesIO(build()))[0],0)

    def test_multiple_minors(self):
        self.assertEqual(decide(BytesIO(build(start=4,repeat=3)))[0],0)

    def test_auxiliary_first(self):
        self.assertEqual(decide(BytesIO(build(reversed_order=True,swapped=True)))[0],0)

    def test_wrong_proof_index(self):
        self.assertEqual(decide(BytesIO(build("false")))[0],1)

    def test_malformed_elimination(self):
        for mode in ("omit","weak","numParams","numMotives","numMinors","numIndices","k","rule","wrong","rename","capture"):
            self.assertNotEqual(decide(BytesIO(build(mode)))[0],0,mode)

    def test_unknown_reference(self):
        code,why=decide(BytesIO(build("scope")))
        self.assertEqual(code,1)
        self.assertIn("undeclared nested rule constant",why)

    def test_scope_reachability(self):
        self.assertEqual(decide(BytesIO(reachable("unreachable")))[0],0)
        for mode in ("app","binder","proj","later","let"):
            code,why=decide(BytesIO(reachable(mode)))
            self.assertEqual(code,1)
            self.assertIn("undeclared nested rule constant",why)


def reachable(mode, seed="Tree"):
    """Change an existing rule's raw DAG. Only its reachable subgraph matters."""
    import json
    from test_nested_function import generate
    rows=[json.loads(r) for r in generate("plain",seed).splitlines()]
    block=rows.pop()
    rule=block["inductive"]["recs"][1]["rules"][0]
    missing=max(row.get("in",0) for row in rows)+1
    rows.append({"in":missing,"str":{"pre":0,"str":"pending"}})
    k=max(row.get("ie",0) for row in rows)+1
    rows.append({"ie":k,"const":{"name":missing,"us":[]}})
    if mode=="app":
        for j in range(48):
            rows.append({"ie":k+1,"app":{"fn":k,"arg":k}})
            k+=1
    if mode=="proj":
        rows.append({"ie":k+1,"proj":{"typeName":1,"struct":k,"idx":0}})
        k+=1
    if mode=="let":
        rows.append({"ie":k+1,"letE":{"name":0,"type":0,"value":k,"body":2,"nondep":False}})
        k+=1
    if mode=="binder":
        rows.append({"ie":k+1,"forallE":{"name":0,"type":k,"body":0,"binderInfo":"default"}})
        k+=1
    if mode!="unreachable":
        rule["rhs"]=k
    rows.append(block)
    if mode=="later":
        rows.append({"def":{"all":[missing],"name":missing,"type":1,"value":0,
                            "levelParams":[],"hints":"abbrev","safety":"safe"}})
    return b"".join((json.dumps(row,separators=(",",":"))+"\n").encode() for row in rows)
