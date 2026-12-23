"""A first-field obstruction for a chain of checked list updates.

All identifiers below are candidates for symbolic verification, never
equations by fiat. The ordinary pass has checked the defining syntax.
A separate transparent pass must reproduce every required reduction
on fresh variables, under the original file budget. This rule can only
refute a closed reflexivity proof, never establish an equality.
"""
from circuit import _Force, _Cell, _spine
from kernel import Pass, _drive
from stream import Decline, Reject, require

NAT, BOOL = ("Nat",), ("Bool",)
ADD, LE = ("Nat","add"), ("Nat","ble")
WRITE = ("Array","set!")
ARRAY, LIST = ("Array",), ("List",)
MK, NIL, CONS = ("Array","mk"), ("List","nil"), ("List","cons")
YES, NO = ("Bool","true"), ("Bool","false")


def _laws(p):
    """Prove the observations needed at a single universe assignment."""
    n, r = p.nf, p.raw
    n.allow_suspension = True
    zero, nat = p.literal(0)
    u = p.zero
    var = lambda j: n.make("V", j)
    pi = lambda a,b: n.make("Pi",a,b)
    apply = lambda h,*args: n.apply_many(h,args)
    succ = lambda a: n.apply(p.successor,a)
    def symbol(name, poly=False):
        require(name in p.known,"missing signature")
        return p.constant(name,(u,) if poly else ())
    def family(name, params, constructors, eta=False):
        info = r.families.get(name)
        require(info is not None,"missing family")
        spec, ctors = info
        require(spec["numParams"] == params and not spec["numIndices"]
                and spec["hasLargeElim"] and not spec["isK"] and spec["hasEta"] == eta
                and [c.name for c in ctors] == constructors, "family shape")
    def spine(t):
        return n._spine(t)
    def recursor(t, name, arity):
        head, args = spine(t)
        h = n.nodes[head]
        require(h[0] == "Rigid" and h[1] not in r.mutual
                and h[1] in r.recursors and len(args) == arity, "primitive recursor")
        spec, _ = r.recursors[h[1]]
        require(r.name(spec["name"]) == name, "recursor owner")
        return args
    family(NAT,0,[("Nat","zero"),("Nat","succ")])
    family(BOOL,0,[NO,YES])
    family(LIST,1,[NIL,CONS])
    family(ARRAY,1,[MK],True)
    sort = n.make("Sort",u.succ())
    boolean, kind = symbol(BOOL)
    yes, ty1 = symbol(YES)
    no, ty2 = symbol(NO)
    add, ta = symbol(ADD)
    le, tl = symbol(LE)
    require(kind == sort and ty1 == ty2 == boolean and ta == pi(nat,pi(nat,nat))
            and tl == pi(nat,pi(nat,boolean)), "arithmetic signature")
    x,y,z,w = (var(j) for j in range(4))
    # Constructor cases on arbitrary variables suffice for closed numerals.
    require(apply(add,x,zero) == x and apply(add,x,succ(y)) == succ(apply(add,x,y))
            and apply(le,zero,y) == yes and apply(le,succ(x),zero) == no
            and apply(le,succ(x),succ(y)) == apply(le,x,y), "arithmetic equations")
    array, at = symbol(ARRAY,True)
    lst, lt = symbol(LIST,True)
    mk, mt = symbol(MK,True)
    nil, nt = symbol(NIL,True)
    cons, ct = symbol(CONS,True)
    update, ut = symbol(WRITE,True)
    a = lambda t: apply(array,t)
    l = lambda t: apply(lst,t)
    require(at == lt == pi(sort,sort) and mt == pi(sort,pi(l(x),a(y)))
            and nt == pi(sort,l(x)) and ct == pi(sort,pi(x,pi(l(y),l(z))))
            and ut == pi(sort,pi(a(x),pi(nat,pi(z,a(w))))), "update signature")
    # A record is eta equal to mk of its projection. Inspect its arbitrary
    # list x, an arbitrary index y and an arbitrary new value z.
    data = apply(mk,nat,x)
    args = recursor(apply(update,nat,data,y,z), BOOL,5)
    def body(fn):
        node = n.nodes[fn]
        require(node[0] == "Lam" and not n.support[node[2]] & 1, "dependent branch")
        return n.instantiate(node[2],zero)
    require(body(args[1]) == data,"fallback changed")
    head, fields = spine(body(args[2]))
    require(head == mk and len(fields) == 2 and fields[0] == nat, "updated payload")
    payload = fields[1]
    projected, actual = n._spine(payload,projections=True)
    proj = n.nodes[projected]
    # If the list is neutral, this projection is blocked. On nil the
    # field is empty. Only the cons case can expose a first element.
    require(proj[0] == "Proj" and list(actual) == [y,z]
            and recursor(proj[3],LIST,5)[4] == x, "unproved list major")
    empty = apply(nil,nat)
    require(n.instantiate(payload,empty) == empty, "nil equation")
    # Drop x. Index, value, old head, tail are henceforth x,y,z,w.
    step = n.instantiate(payload,apply(cons,nat,z,w))
    require(recursor(step,NAT,5)[3] == x, "unproved index major")
    # Drop x again. Value, old head, tail are x,y,z. On a neutral
    # index the checked recursor above cannot expose a constructor.
    require(n.instantiate(step,zero) == apply(cons,nat,x,z), "zero equation")
    head, fields = spine(n.instantiate(step,succ(w)))
    require(head == cons and len(fields) == 3 and list(fields[:2]) == [nat,y],
            "successor equation")
    require(not (n.proof_step or p.budget.pending_k or p.budget.pending_application
                 or p.budget.abstracted), "guarded equations")

class _View(_Force):
    def __init__(self,*args):
        super().__init__(*args)
        self.numbers = {}

    def number(self, t):
        original, value = t, 0
        while True:
            self.budget.tick()
            if t in self.numbers:
                value += self.numbers[t]
                break
            if isinstance(t.expr,tuple) and t.expr[0] == "number" and not t.stack:
                value += t.expr[1]
                break
            head, _, xs = yield self.force(t)
            if head == ("rigid",("Nat","zero")) and not xs:
                break
            require(head == ("rigid",("Nat","succ")) and len(xs)==1, "open number")
            t, value = xs[0], value + 1
        require(0 <= value and value.bit_length() <= 1024,"numeric width")
        if len(self.numbers)<8192:
            self.numbers[original] = value
        return value

    def primitive(self,name,args):
        if name == WRITE and len(args)==4:
            # Residual, not a constructor. No eliminator may consume it.
            return ("update",)
        if name in (LE,ADD) and len(args)==2:
            x = yield self.number(args.pop())
            y = yield self.number(args.pop())
            if name == ADD:
                require((x+y).bit_length()<=1024,"sum width")
                return ("number",x+y)
            return ("rigid",YES if x<=y else NO)
        return None

    def first(self, value):
        head, _, xs = _drive(self.force(value))
        require(head == ("rigid",MK) and len(xs)==2, "array expected")
        h, _, fields = _drive(self.force(xs[0]))
        require(h == ("rigid",CONS) and len(fields)==3, "nonempty list expected")
        return _drive(self.number(fields[1]))

    def excludes(self, left, right):
        h, _, _ = _drive(self.force(left))
        if h == ("update",):
            left,right = right,left
        observed = self.first(left)
        while True:
            self.budget.tick()
            head, _, xs = _drive(self.force(right))
            if head != ("update",):
                return self.first(right) != observed
            require(len(xs)==4, "update arity")
            value,index,right,_ = xs
            # To introduce the observed value at the front requires
            # BOTH that exact value and the zero index. If either fails,
            # any equality of first elements would require the same
            # equality at the preceding array, regardless of the guard.
            if _drive(self.number(value)) == observed and _drive(self.number(index)) == 0:
                return False


def _claim(p,d):
    f = p.raw.exprs
    eq,(ty,left,right) = _spine(f,d.annotation,3)
    ctor,args = _spine(f,d.value,2)
    require(args[0]==ty and args[1] in (left,right) and left!=right
            and ctor[2]==eq[2] and len(eq[2])==1, "claim")
    family=p.raw.families.get(eq[1])
    require(family is not None and len(family[1])==1
            and family[1][0].name==ctor[1], "constructor")
    n=p.nf
    n.allow_suspension=True
    p.keep_data=True
    _,sort=p.infer(d.annotation,())
    require(n.sort(sort).zero,"statement")
    _drive(p._type_only(d.value,()))
    carrier,kind=p.infer(ty,())
    level=n.sort(kind)
    require(level==p.zero.succ() and p.level(eq[2][0],())==level, "ground type")
    arr,_=p.constant(ARRAY,(p.zero,))
    nat,_=p.constant(NAT,())
    require(carrier==n.apply(arr,nat),"carrier")
    head,sig=p.constant(eq[1],(level,))
    _,ct=p.constant(ctor[1],(level,))
    x,y=n.make("V",0),n.make("V",1)
    pi=lambda a,b:n.make("Pi",a,b)
    ap=lambda a,b:n.make("App",a,b)
    require(sig==pi(kind,pi(x,pi(y,sort))) and ct==pi(kind,pi(x,ap(ap(ap(head,y),x),x))),
            "reflexivity")
    require(not (n.proof_step or p.budget.pending_k or p.budget.pending_application
                 or p.budget.abstracted),"guarded claim")
    return left,right


def _test(q,d):
    class Private(Pass):
        def _data_or_iterator(self,d):
            return True
    p=Private(q.raw,q.known,q.budget,q.zero)
    try:
        left,right=_claim(p,d)
    finally:
        q.budget.peak_nodes=max(q.budget.peak_nodes,len(p.nf.nodes))
    del p
    _laws(q)
    force=_View(q.raw,q.known,q.budget,q.nf.node_limit-len(q.nf.nodes))
    try:
        return force.excludes(force.thunk(left,()),force.thunk(right,()))
    finally:
        q.budget.peak_nodes=max(q.budget.peak_nodes,len(q.nf.nodes)+force.cells[1])


def different_front(reader,known,budget,zero,decl):
    if (not budget.adaptive or budget.pending_k or budget.pending_application
            or budget.abstracted or decl.params or decl.tag!="thm"
            or reader.exprs[decl.annotation][0]!="app"):
        return False
    q=Pass(reader,known,budget,zero)
    try:
        return _test(q,decl)
    except (Decline,Reject):
        return False
    finally:
        budget.peak_nodes=max(budget.peak_nodes,len(q.nf.nodes))
        budget.pending_application=budget.pending_k=budget.abstracted=False
