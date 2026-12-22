"""Independent cases for unused operands and closed default arguments."""
from io import BytesIO
import unittest
from sprigpi import decide
from test_families import install
from test_recursor import choice, Block, bind, pi, lam, app, translate


def assume(e,title,ty):
    n = e.name(title)
    e.rows.append({"axiom":dict(name=n,type=ty,isUnsafe=False,levelParams=[])})
    return e.const(n)


def direction():
    b = choice()
    e = install(b)
    return e,e.const(b.name),e.const(b.ctors[0]["name"]),e.const(b.ctors[1]["name"]),e.const(b.rec_name,e.one)


def gate(left_first, second_left, expected_left, replay=False, fault=None):
    e,t,left,right,rec = direction()
    # The first constructor selects a constant left result. The other
    # constructor forwards its second argument.
    motive = e.lam(t,t)
    val = translate(e,lam("a",t,lam("b",t,app(rec,motive,left,"b","a"))))
    fn = e.const(e.decl("route",e.pi(t,e.pi(t,t)),val))
    second = left if second_left else right
    arg = e.app(e.lam(t,e.x),second)
    if fault == "type":
        arg = e.app(e.lam(e.prop,e.x),e.pi(e.prop,e.x))
    elif fault == "free":
        arg = e.app(e.lam(t,e.x),e.x)
    elif fault == "unknown":
        arg = e.app(e.lam(t,e.x),e.const(e.name("missing")))
    elif fault == "bad-input":
        arg = e.app(e.lam(t,e.x),e.prop)
    elif fault == "bad-level":
        ident = e.identity()
        wrong = e.app(e.app(e.const(ident,0),t),second)
        arg = e.app(e.lam(t,e.x),wrong)
    term = e.app(e.app(fn,left if left_first else right),arg)
    pred = assume(e,"predicate",e.pi(t,e.prop))
    witness = assume(e,"witness",e.app(pred,left if expected_left else right))
    ty = e.app(pred,term)
    if replay:
        ty = e.const(e.decl("goal",e.prop,ty))
    e.decl("verify",ty,witness,tag="thm")
    return e.bytes()


def default_block(mode,dependent=True):
    e,t,left,right,_ = direction()
    u = e.name("v")
    sort = e.expr("sort",e.level("param",u))
    annotation = e.pi(sort,e.pi(t,sort))
    value = e.lam(sort,e.lam(t,e.y))
    head = e.decl("annotate",annotation,value,(u,),tag="opaque" if mode=="opaque" else "def")
    aux = e.decl("auxiliary",t,left)
    default = e.const(aux)
    if mode == "wrong-default":
        default = e.const(e.decl("other",e.prop,e.pi(e.prop,e.x)))
    elif mode == "unknown":
        default = e.const(e.name("missing"))
    elif mode == "wrong-arity":
        default = e.const(aux,e.one)
    level = 0 if dependent else e.one
    if mode == "wrong-level":
        level = e.one if dependent else 0
    wrapper = e.const(head,level)
    b = Block("Carrier")
    b.e = e
    b.name = e.name("Carrier")
    b.rec_name = b.child("rec")
    b.motive = e.name("motivelevel")
    b.w = e.level("param",b.motive)
    b.out = e.expr("sort",b.w)
    params = [("p",e.prop)]
    b.spec.update(name=b.name,all=[b.name],type=e.pi(e.prop,e.type),numParams=1,
                  hasEta=True,hasProjections=True)
    b.rec.update(name=b.rec_name,all=[b.name],levelParams=[b.motive],numParams=1)
    carrier = app(e.const(b.name),"p")
    payload = "p" if dependent else e.prop
    field = app(wrapper,payload,default)
    mk = e.const(b.constructor("build",params,[("x",field)],carrier))
    domain = t if mode=="minor" else payload
    conclusion = app("m",app(mk,"p","x"))
    prefix = params+[("m",pi("z",carrier,b.out)),("k",pi("x",domain,conclusion))]
    b.rec["type"] = translate(e,bind(prefix+[("z",carrier)],app("m","z")))
    rhs = app("k",right if mode=="rhs" else "x")
    b.rule(0,bind(prefix+[("x",t if mode=="binder" else payload)],rhs,lam))
    return install(b).bytes()


class Shortcuts(unittest.TestCase):
    def test_constructor_selected_function(self):
        for replay in (False,True):
            for a in (False,True):
                for b in (False,True):
                    for expected in (False,True):
                        code,msg = decide(BytesIO(gate(a,b,expected,replay)))
                        self.assertEqual(code,0 if (a or b)==expected else 1,(replay,a,b,expected,msg))

    def test_unselected_operand_still_requires_a_derivation(self):
        for fault in ("free","type","unknown","bad-input","bad-level"):
            for replay in (False,True):
                code,msg = decide(BytesIO(gate(True,False,True,replay,fault)))
                self.assertNotEqual(code,0,(replay,fault,msg))

    def test_closed_default_with_shared_parameter(self):
        for dep in (False,True):
            code,msg = decide(BytesIO(default_block("ok",dep)))
            self.assertEqual(code,0,msg)
            for fault in ("opaque","wrong-default","unknown","wrong-level","wrong-arity","minor","binder","rhs"):
                code,msg = decide(BytesIO(default_block(fault,dep)))
                self.assertNotEqual(code,0,(dep,fault,msg))


if __name__ == "__main__":
    unittest.main()
