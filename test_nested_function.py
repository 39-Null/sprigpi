"""Independently construct an indexed fold over sequences of functions."""
from io import BytesIO
import unittest

from sprigpi import decide
# The small family fixture is shared with verification/factory.py.
from test_sprigpi import Example
from test_recursor import Block, bind, pi, lam, app, translate
from test_families import install

def family(e, title, defs, *, param=None, poly=False, high=None):
    """One family, optional single parameter, arbitrary direct fields, no indices."""
    b=Block(title)
    b.e=e
    b.name=e.name(title)
    b.rec_name=b.child("rec")
    b.motive=e.name("motive"+title)
    b.w=e.level("param",b.motive)
    b.out=e.expr("sort",b.w)
    e.fam[title]=b.name
    e.fam[title+'.rec']=b.rec_name
    level_params=[]
    use=[]
    sort=e.type if high is None else high
    if poly:
        level_params=[e.name('univ'+title)]
        use=[e.level('param',level_params[0])]
        sort=e.expr('sort',e.level('succ',use[0]))
        param=sort
    pars=[('a',param)] if param is not None else []
    par=['a'] if pars else []
    t=app(e.const(b.name,*use),*par)
    recursive=any(v=='self' for _,fs in defs for v in fs)
    eta=len(defs)==1 and not recursive
    b.spec.update(name=b.name,all=[b.name],numParams=len(pars),type=translate(e,bind(pars,sort)),
                  levelParams=level_params,isRec=recursive,hasEta=eta,hasProjections=eta)
    b.rec.update(name=b.rec_name,all=[b.name],levelParams=[b.motive]+level_params,numParams=len(pars))
    prefix=pars+[('m',pi('obj',t,b.out))]
    cases=[]
    for i,(name,fs) in enumerate(defs):
        fields=[('v'+str(j),t if v=='self' else v) for j,v in enumerate(fs)]
        vnames=[x for x,_ in fields]
        ctor=b.constructor(name,pars,fields,t)
        e.fam[title+'.'+name]=ctor
        output=app('m',app(e.const(ctor,*use),*par,*vnames))
        nested=[x for (x,_),v in zip(fields,fs) if v=='self']
        k='minor'+str(i)
        prefix.append((k,bind(fields+[('ih'+x,app('m',x)) for x in nested],output)))
        cases.append((k,fields,nested))
    b.rec['type']=translate(e,bind(prefix+[('major',t)],app('m','major')))
    call=app(e.const(b.rec_name,b.w,*use),*(x for x,_ in prefix))
    for i,(k,fields,nested) in enumerate(cases):
        body=app(k,*(x for x,_ in fields),*(app(call,x) for x in nested))
        b.rule(i,bind(prefix+fields,body,lam))
    install(b)
    return b

def constant(e,key,*levels):
    return e.const(e.fam[key],*levels)




def generate(mode="", seed="Oak", *, open_major=False, flipped=False, order=(0, 1, 2), layer=0, variable=False):
    b=Block(seed)
    e=b.e
    e.fam={}
    family(e, "Shade", [("light", []), ("dark", [])])
    family(e, "Chain", [("end", []), ("push", ["a", "self"])], poly=True)
    d=constant(e,"Shade")
    light=constant(e,"Shade.light")
    dark=constant(e,"Shade.dark")
    chain=constant(e,"Chain",0)
    end=constant(e,"Chain.end",0)
    push=constant(e,"Chain.push",0)
    t=e.const(b.name)
    ls=app(chain,t)
    fun=pi("u",d,ls)
    fs=app(chain,fun)
    b.spec.update(numNested=2,hasProjections=True,isRec=True,type=e.type)
    maker=e.const(b.constructor("node",[],[("fs",fs)],t))
    recs=[b.rec_name,b.child("rec_1"),b.child("rec_2")]
    prefix=[
        ("M",pi("q",t,b.out)),
        ("F",pi("q",fs,b.out)),
        ("L",pi("q",ls,b.out)),
        ("node",bind([("f",fs),("i",app("F","f"))],app("M",app(maker,"f")))),
        ("fn",app("F",app(end,fun))),
        ("fc",bind([("f",fun),("r",fs),("h",pi("z",d,app("L",app("f","z")))),
                    ("i",app("F","r"))],app("F",app(push,fun,"f","r")))),
        ("ln",app("L",app(end,t))),
        ("lc",bind([("a",t),("r",ls),("h",app("M","a")),("i",app("L","r"))],
                   app("L",app(push,t,"a","r"))))]
    rec_args=[a for a,_ in prefix]
    visit=lambda i,arg:app(e.const(recs[i],b.w),*rec_args,arg)
    def rule(ctor,slots,out):
        v=bind(prefix+slots,out,lam)
        return dict(ctor=ctor,nfields=len(slots),rhs=translate(e,v))
    branch=lam("u",d,visit(1 if mode=="swap" else 2, app("f",light if mode=="drop" else "u")))
    rules=[
        [rule(b.ctors[0]["name"], [("f",fs)],app("node","f",visit(1,"f")))],
        [rule(e.fam["Chain.end"],[], "ln" if mode=="base" else "fn"),
         rule(e.fam["Chain.push"],[("f",fun),("r",fs)],app("fc","f","r",branch,visit(1,"r")))],
        [rule(e.fam["Chain.end"],[],"ln"),
         rule(e.fam["Chain.push"],[("a",t),("r",ls)],
              app("lc","a","r",visit(0,"a"),visit(2,"r")))]]
    declarations=[]
    for i,kind in enumerate((t,fs,ls)):
        ty=bind(prefix+[("obj",kind)],app(["M","F","L"][i],"obj"))
        rec=dict(b.rec,name=recs[i],numMotives=3,numMinors=5,rules=rules[i],type=translate(e,ty))
        declarations.append(rec)
    if mode=="width":rules[1][1]["nfields"]=1
    if mode=="motive":declarations[2]["numMotives"]=2
    if mode=="minor":declarations[1]["numMinors"]=4
    if mode=="omitted":rules[2].pop()
    if mode=="extra":rules[1].append(rules[1][0])
    if mode=="misnamed":declarations[1]["name"]=b.child("rec_3")
    if mode=="owner":declarations[0]["rules"][0]["ctor"]=e.fam['Chain.end']
    if mode=="reverse":rules[2].reverse()
    e.rows.append(dict(inductive=dict(types=[b.spec],ctors=b.ctors,recs=[declarations[j] for j in order])))
    if mode:return e.bytes()
    # Constant motives at Shade. First step goes through both chain
    # instantiations and a pointwise call, then chooses the leaf.
    def fn(args,v):return bind(args,v,lam)
    out="outside" if open_major else light
    args=[lam("x",ty,d) for ty in (t,fs,ls)]+[
        fn([("x",fs),("q",d)],"q"),out,
        fn([("x",fun),("r",fs),("k",pi("v",d,d)),("q",d)],app("k",dark)),
        dark,fn([("x",t),("r",ls),("h",d),("q",d)],"h")]
    leaf=app(maker,app(end,fun))
    items=app(push,t,leaf,app(end,t))
    jobs=app(push,fun,"walk" if variable else lam("key",d,items),app(end,fun))
    tree=app(maker,jobs)
    value=app(e.const(recs[layer],e.one),*args,(tree,jobs,items)[layer])
    badge=e.name("Badge")
    e.rows.append(dict(axiom=dict(name=badge,type=e.pi(d,e.type),levelParams=[],isUnsafe=False)))
    binders=([("outside",d)] if open_major else [])+[("w",app(e.const(badge),value))]
    if variable:
        assert layer in (0,1)
        binders.insert(0,("walk",fun))
        out=app(e.const(recs[2],e.one),*args,app("walk",light if flipped else dark))
    elif flipped:
        out=dark
    e.decl("visit",translate(e,bind(binders,app(e.const(badge),out))),
           translate(e,fn(binders,"w")))
    return e.bytes()


class Functional(unittest.TestCase):
    def test_closed(self):
        for owner in range(3):
            raw=generate(layer=owner)
            code,msg=decide(BytesIO(raw))
            self.assertEqual(code,0,msg)

    def test_open(self):
        for owner in range(3):
            raw=generate(open_major=True,layer=owner)
            code,msg=decide(BytesIO(raw))
            self.assertEqual(code,0,msg)

    def test_open_field_and_open_minor(self):
        for owner in (0,1):
            for flipped in (False, True):
                raw=generate(variable=True,open_major=True,flipped=flipped,layer=owner)
                code,msg=decide(BytesIO(raw))
                self.assertEqual(code==0,not flipped,msg)

    def test_wrong_result(self):
        for owner in range(3):
            code,msg=decide(BytesIO(generate(layer=owner,flipped=True)))
            self.assertNotEqual(code,0,msg)

    def test_forged_induction(self):
        for mode in ("swap","drop","base"):
            code,msg=decide(BytesIO(generate(mode)))
            self.assertEqual(code,2,msg)
            self.assertIn("functional nested rule",msg)

    def test_disordered(self):
        for mode in ("width","motive","minor","omitted","extra","misnamed","owner","reverse"):
            code,msg=decide(BytesIO(generate(mode)))
            self.assertNotEqual(code,0,msg)
