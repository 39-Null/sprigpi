"""Adversarial cases for delayed opaque membership and direct recursive fields."""
from io import BytesIO
import unittest
from sprigpi import decide
from test_families import install
from test_recursor import Block, bind, app, pi, lam, translate
from test_sprigpi import Example


def assume(e,title,ty):
    n = e.name(title)
    e.rows.append({"axiom":dict(name=n,type=ty,isUnsafe=False,levelParams=[])})
    return e.const(n)


def grouped(mode):
    e = Example()
    a,b,c = (e.name(s) for s in ("left","right","foreign"))
    default = e.pi(e.prop,e.x)
    def emit(name,body,names,kind="opaque"):
        row = dict(name=name,levelParams=[],all=names,type=e.prop,value=body)
        if kind == "opaque":
            row["isUnsafe"] = mode=="unsafe"
        else:
            row.update(hints="abbrev",safety="safe")
        e.rows.append({kind:row})
    x,y = e.const(a),e.const(b)
    names = {"anonymous":[b,0], "duplicate":[b,b], "absent":[a,c]}.get(mode,[a,b])
    value = {"self":y,"forward":x,"early-type":e.prop}.get(mode,default)
    emit(b,value,names,"def" if mode=="transparent" else "opaque")
    if mode == "partial":
        return e.bytes()
    e.decl("between",e.prop,y)
    if mode == "overlap":
        emit(c,default,[c,a])
    if mode == "duplicate-member":
        emit(b,default,[a,b])
    group = {"reversed":[b,a],"changed":[a,c],"empty":[],"singleton":[a]}.get(mode,[a,b])
    emit(a,e.prop if mode=="late-type" else y,group)
    if mode == "leak":
        pred = assume(e,"predicate",e.pi(e.prop,e.prop))
        proof = assume(e,"witness",e.app(pred,x))
        e.decl("notTransparent",e.app(pred,y),proof,tag="thm")
    return e.bytes()


def recursive(mode):
    b = Block("Rose")
    e = b.e
    u = e.name("u")
    sort = e.expr("sort",e.level("param",u))
    a = assume(e,"payload",e.type)
    default = assume(e,"fallback",a)
    h = e.decl("optional",e.pi(sort,e.pi(e.x,sort)),e.lam(sort,e.lam(e.x,e.y)),(u,),
               tag="opaque" if mode=="opaque" else "def")
    wrapper = app(e.const(h,0 if mode=="wrong-level" else e.one),a,
                  a if mode=="wrong-value" else default)
    b.spec.update(type=e.type,isRec=True)
    t = e.const(b.name)
    def slots(d):
        return [("l",t),("r",t),("p",d)]
    mk = e.const(b.constructor("new",[],slots(wrapper),t))
    ih = [("x",app("m","l")),("y",app("m","l" if mode=="ih" else "r"))]
    goal = app("m",app(mk,"l","r","p"))
    prefix = [("m",pi("a",t,b.out)),
              ("k",bind(slots(e.prop if mode=="domain" else a)+ih,goal))]
    b.rec["type"] = translate(e,bind(prefix+[("z",t)],app("m","z")))
    def call(x):
        return app(e.const(b.rec_name,b.w),"m","k",x)
    body = app("k","l","r","p",call("l"),call("l" if mode=="rhs" else "r"))
    b.rule(0,bind(prefix+slots(e.prop if mode=="rule-domain" else a),body,lam))
    return install(b).bytes()


class GroupSupport(unittest.TestCase):
    def test_backwards_group_with_interleaved_consumer(self):
        self.assertEqual(decide(BytesIO(grouped("valid")))[0],0)

    def test_opaque_group_membership(self):
        for mode in ("anonymous","duplicate","absent","partial","reversed","overlap","changed",
                     "duplicate-member","empty","singleton","unsafe","transparent"):
            code,msg = decide(BytesIO(grouped(mode)))
            self.assertNotEqual(code,0,(mode,msg))

    def test_group_does_not_extend_scope_or_hide_type_errors(self):
        for mode in ("self","forward","early-type","late-type","leak"):
            code,msg = decide(BytesIO(grouped(mode)))
            self.assertEqual(code,1,(mode,msg))

    def test_direct_recursion_does_not_erase_induction_hypotheses(self):
        code,msg = decide(BytesIO(recursive("valid")))
        self.assertEqual(code,0,msg)
        for mode in ("opaque","wrong-level","wrong-value","ih","domain","rhs","rule-domain"):
            code,msg = decide(BytesIO(recursive(mode)))
            self.assertNotEqual(code,0,(mode,msg))


if __name__ == "__main__":
    unittest.main()
