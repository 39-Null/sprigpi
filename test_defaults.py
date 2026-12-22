"""Checked optional argument types, with fresh declarations and adversarial variants."""
from io import BytesIO
from itertools import product
import unittest

from sprigpi import decide
from test_families import install
from test_recursor import Block, app, bind, lam, pi, translate


def generate(*, wrapper="def", ctor="wrapped", minor="bare", rule="bare",
             rule_minor=None, params=False, indexed=False, recursive=False,
             dependent=False, bad_body=False, bad_conclusion=False):
    b = Block("Packet")
    e = b.e
    u = e.name("v")
    sort = e.expr("sort", e.level("param",u))
    annotation = e.pi(sort,e.pi(e.x,sort))
    val = e.lam(sort,e.lam(e.x,e.y))
    name = "annotation"
    if wrapper == "axiom":
        h = e.name(name)
        e.rows.append({"axiom":dict(name=h,type=annotation,levelParams=[u],isUnsafe=False)})
    else:
        if wrapper == "computed":
            val = e.lam(sort,e.lam(e.x,e.let(sort,e.y,e.x)))
        if wrapper == "second":
            val = e.lam(sort,e.lam(e.x,e.x))
        h = e.decl(name,annotation,val,(u,), tag="opaque" if wrapper == "opaque" else "def")
    v = e.pi(e.prop,e.x)
    w = e.const(h,e.one)
    default = "a" if dependent else v
    wrapped = app(w,e.prop,default)
    tags = {
        "bare": e.prop,
        "wrapped": wrapped,
        "nested": app(w,wrapped,default),
        "wrong": e.type,
        "universe": app(e.const(h,0),e.prop,default),
        "unbound": app(w,e.prop,e.expr("bvar",77)),
        "arity": app(e.const(h),e.prop,default),
        "wrong_value": app(w,e.prop,e.type),
    }

    common = [("p",e.prop)] if params else []
    pp = ["p"] if params else []
    index = [("i",e.prop)] if indexed else []
    idx = ["i"] if indexed else []
    b.spec.update(type=translate(e,bind(common+index,e.type)), numParams=len(pp),
                  numIndices=len(idx), isRec=recursive, hasEta=not recursive and not indexed,
                  hasProjections=not recursive and not indexed)
    b.rec.update(numParams=len(pp), numIndices=len(idx))
    base = app(e.const(b.name),*pp)
    target = app(base,*idx)
    fields = lambda kind: [("a",e.prop),("b",tags[kind])] + ([("r",base)] if recursive else [])
    names = [k for k,_ in fields(ctor)]
    mk = e.const(b.constructor("record",common,fields(ctor),app(base,"a") if indexed else base))
    motive = bind(index+[("obj",target)],b.out)
    args = ["b","a"] if bad_conclusion else names
    final = app("m",*(["a"] if indexed else []),app(mk,*pp,*args))
    ih = [("ih",app("m","r"))] if recursive else []
    def prefix(kind):
        return common+[("m",motive),("k",bind(fields(kind)+ih,final))]
    b.rec["type"] = translate(e,bind(prefix(minor)+index+[("obj",target)],app("m",*idx,"obj")))
    passed = ["b","a"] if bad_body else names
    if recursive:
        passed = passed+[app(e.const(b.rec_name,b.w),*pp,"m","k","r")]
    b.rule(0,bind(prefix(rule_minor or minor)+fields(rule),app("k",*passed),lam))
    return install(b).bytes()


class Defaults(unittest.TestCase):
    def check(self, success, **kw):
        code, msg = decide(BytesIO(generate(**kw)))
        self.assertEqual(code == 0,success,(kw,msg))

    def test_distinct_minor_and_rule_fields(self):
        for minor, rule_minor, rule in product(("bare","wrapped"),repeat=3):
            for dep in (False,True):
                self.check(True,minor=minor,rule=rule,rule_minor=rule_minor,dependent=dep)

    def test_forged_or_nontransparent_wrapper(self):
        for kind in ("axiom","computed","opaque","second"):
            self.check(False,wrapper=kind)
        # An opaque declaration is legal when no erasure is requested.
        self.check(True,wrapper="opaque",minor="wrapped",rule="wrapped")

    def test_malformed_fields_in_each_context(self):
        for where in ("minor","rule_minor","rule","ctor"):
            for bad in ("universe","wrong","arity","wrong_value","unbound","nested"):
                self.check(False,**{where:bad})

    def test_no_wrapper_introduction(self):
        for where in ("minor","rule_minor","rule"):
            self.check(False,ctor="bare",**{where:"wrapped"})

    def test_no_rule_or_motive_rewriting(self):
        self.check(False,bad_body=True)
        self.check(False,bad_conclusion=True)

    def test_scoped_family_restrictions(self):
        for where in ("params","indexed","recursive"):
            self.check(True,minor="wrapped",rule="wrapped",**{where:True})
            self.check(False,**{where:True})


if __name__ == "__main__":
    unittest.main()
