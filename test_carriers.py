"""Build uniform mutual containers and generic/specialized folds independently."""
from io import BytesIO
import unittest
from sprigpi import decide
from test_recursor import Block, app, bind, lam, pi, translate
from test_nested_function import family, constant


def build(mode="", *, seed="Elm", order=(0,1,2), swap=False,
          wrong=False, free=False, layer=0):
    #   A p = pack p        B p = wrap (A p)
    #   T = bottom | branch (B T)
    # Fold with constant motives that threads the bottom value all the
    # way out, including through the first carrier's element field.
    tree = Block(seed)
    e = tree.e
    e.fam = {}
    family(e,"Tone",[("left",[]),("right",[])])
    tone, left, right = [constant(e,name) for name in ("Tone","Tone.left","Tone.right")]
    a,b = Block("A"),Block("B")
    for q,title in ((a,"Box"),(b,"Holder")):
        q.e = e
        q.name = e.name(seed+title)
        q.rec_name = q.child("rec")
    names = [a.name,b.name]
    for q in (a,b):
        q.spec.update(name=q.name,all=names,numParams=1,isRec=True,
                      hasProjections=True,type=e.pi(e.type,e.type))
        q.rec.update(name=q.rec_name,all=names,numParams=1,numMotives=2,levelParams=[tree.motive])
    pa = [("p",e.type)]
    first, second = e.const(a.name),e.const(b.name)
    p, q = app(first,"p"),app(second,"p")
    pack = e.const(a.constructor("pack",pa,[("v","p")],p))
    wrap = e.const(b.constructor("wrap",pa,[("s",p)],q))
    def rule(row,prefix,fields,rhs):
        return dict(ctor=row["name"],nfields=len(fields),
                    rhs=translate(e,bind(prefix+fields,rhs,lam)))
    def visit(rec,ps,major):
        return app(e.const(rec,tree.w),*(x for x,_ in ps),major)
    def make(rec,title,ty,ps,rules,count):
        return dict(rec,numMinors=count,rules=rules,
                    type=translate(e,bind(ps+[("m",ty)],app(title,"m"))))
    xs = pa + [("J",pi("m",p,tree.out)),("K",pi("m",q,tree.out)),
               ("j",pi("v","p",app("J",app(pack,"p","v")))),
               ("k",bind([("s",p),("h",app("J","s"))],app("K",app(wrap,"p","s"))))]
    ra = rule(a.ctors[0],xs,[("v","p")],app("j","v"))
    ih = visit(b.rec_name if mode=="parameter call" else a.rec_name,xs,"s")
    rb = rule(b.ctors[0],xs,[("s",p)],app("k","s",ih))
    primary = [make(a.rec,"J",p,xs,[ra],2),make(b.rec,"K",q,xs,[rb],2)]
    if mode=="field":b.ctors[0]["type"]=translate(e,bind(pa+[("s",pi("_",p,p))],q))
    if mode=="param":b.ctors[0]["numParams"]=0
    if mode=="result":a.ctors[0]["type"]=translate(e,bind(pa+[("v","p")],q))
    if mode=="base rule":ra["rhs"]=rb["rhs"]
    if mode=="eta":a.spec["hasEta"]=True
    if mode=="index":primary[1]["numIndices"]=1
    if mode=="empty":primary[0]["rules"]=[]
    e.rows.append(dict(inductive=dict(types=[a.spec,b.spec],ctors=a.ctors+b.ctors,
                                       recs=primary[::-1] if swap else primary)))
    t = e.const(tree.name)
    at, bt = app(first,t),app(second,t)
    tree.spec.update(numNested=2,type=e.type,isRec=True)
    stop = e.const(tree.constructor("bottom",[],[],t))
    step = e.const(tree.constructor("branch",[],[("z",bt)],t))
    recs = [tree.rec_name, tree.child("rec_1"), tree.child("rec_2")]
    ys = [("I",pi("_",t,tree.out)),("J",pi("_",at,tree.out)),("K",pi("_",bt,tree.out)),
          ("end",app("I",stop)),
          ("step",bind([("z",bt),("h",app("K","z"))],app("I",app(step,"z")))),
          ("pack",bind([("x",t),("h",app("I","x"))],app("J",app(pack,t,"x")))),
          ("wrap",bind([("x",at),("h",app("J","x"))],app("K",app(wrap,t,"x"))))]
    rs = [[rule(tree.ctors[0],ys,[],"end"),
           rule(tree.ctors[1],ys,[("z",bt)],app("step","z",visit(recs[1 if mode=="inner" else 2],ys,"z")))],
          [rule(a.ctors[0],ys,[("x",t)],app("pack","x",visit(recs[0],ys,"x")))],
          [rule(b.ctors[0],ys,[("x",at)],app("wrap","x",visit(recs[1],ys,"x")))]]
    decls = [make(dict(tree.rec,name=recs[i],numMotives=3),title,ty,ys,rs[i],4)
             for i,(title,ty) in enumerate(zip(("I","J","K"),(t,at,bt)))]
    if mode=="motives":decls[2]["numMotives"]=2
    if mode=="minors":decls[1]["numMinors"]=3
    if mode=="width":rs[1][0]["nfields"]=2
    if mode=="missing":rs[2].pop()
    if mode=="owner":rs[0][1]["ctor"]=a.ctors[0]["name"]
    if mode=="switch":decls[1]["type"]=decls[2]["type"]
    if mode=="binding":rs[1][0]["rhs"]=rs[2][0]["rhs"]
    if mode=="major":rs[0].reverse()
    e.rows.append(dict(inductive=dict(types=[tree.spec],ctors=tree.ctors,recs=[decls[j] for j in order])))
    if mode:return e.bytes()
    target = "external" if free else left
    def take(ty):
        return lam("x",ty,lam("h",tone,"h"))
    if layer < 3:
        one, two = app(pack,t,stop),app(wrap,t,app(pack,t,stop))
        major = (app(step,two),one,two)[layer]
        args = [lam("m",ty,tone) for ty in (t,at,bt)] + [target,take(bt),take(t),take(at)]
        value = app(e.const(recs[layer],e.one),*args,major)
    else:
        box = app(first,tone)
        args = [tone,lam("_",box,tone),lam("_",app(second,tone),tone),lam("x",tone,"x"),take(box)]
        major = app(pack,tone,target)
        if layer==4:major=app(wrap,tone,major)
        value = app(e.const((a,b)[layer-3].rec_name,e.one),*args,major)
    badge = e.name("Tag")
    e.rows.append(dict(axiom=dict(name=badge,type=e.pi(tone,e.type),levelParams=[],isUnsafe=False)))
    slots = ([("external",tone)] if free else []) + [("w",app(e.const(badge),value))]
    e.decl("check",translate(e,bind(slots,app(e.const(badge),right if wrong else target))),
           translate(e,bind(slots,"w",lam)))
    return e.bytes()


MUTATIONS = ("field","param","result","base rule","eta","index","empty",
             "parameter call","inner","motives","minors","width","missing",
             "owner","switch","binding","major")


class Carriers(unittest.TestCase):
    def test_direct_specialization(self):
        for layer in range(3):
            code,msg = decide(BytesIO(build(layer=layer)))
            self.assertEqual(code,0,msg)

    def test_generic(self):
        for layer in (3,4):
            code,msg = decide(BytesIO(build(layer=layer,swap=True)))
            self.assertEqual(code,0,msg)

    def test_open_and_wrong(self):
        for i in range(5):
            for wrong in (False,True):
                code,msg=decide(BytesIO(build(layer=i,wrong=wrong,free=True)))
                self.assertEqual(code,int(wrong),msg)

    def test_malformed(self):
        for mode in MUTATIONS:
            code,msg = decide(BytesIO(build(mode)))
            self.assertIn(code,(1,2),(mode,msg))


if __name__ == "__main__":
    unittest.main()
