"""Private finite callback certificates, used only to complete a proof.

The evaluator never assumes a library function has its usual semantics.
A callback is first reduced on an over-approximation of its argument
range. If that observation is uniform, the *original* producer is run,
checking each actual demand against the certified range. The proof
witness and all unobserved fields are unavailable throughout evaluation.
"""
from circuit import _Cell, _Force
from kernel import Pass, _drive
from reductions import project
from stream import Decline, Reject, require


FOLD = ("Nat","decidableForallFin")
PRODUCT = ("Nat","mul")
FIN = ("Fin","mk")
INTRO = ("Decidable","intro")
TRUE, FALSE = ("Bool","true"), ("Bool","false")


class _Finite(_Force):
    # All synthetic components are observations of reductions of checked
    # terms, never new raw terms or a source of typing judgments.
    def __init__(self, *args):
        super().__init__(*args)
        self.unknown = _Cell(self.cells, ("unavailable",))
        self.reserved = 0

    def reserve(self, size):
        """Charge even transient coordinate collections to this arena."""
        require(0 <= size <= self.cells[2] - self.cells[1], "coordinate capacity")
        self.cells[2] -= size
        self.reserved += size

    def integer(self, t):
        """Read every constructor. No abstract input can pass this test."""
        out = 0
        while True:
            self.budget.tick()
            h, _, xs = yield self.force(t)
            if h == ("rigid", ("Nat","zero")) and not xs:
                return out
            require(h == ("rigid", ("Nat","succ")) and len(xs) == 1,
                    "unresolved numeral")
            out += 1
            require(out <= 256, "finite numeral width")
            t = xs[0]

    def bit(self, t):
        head, _, xs = yield self.force(t)
        require(head == ("rigid", INTRO) and len(xs) == 3, "decision constructor")
        result, _, tail = yield self.force(xs[1])
        require(result in (("rigid",TRUE),("rigid",FALSE)) and not tail,
                "noncanonical decision")
        return result

    def callback(self, token, args):
        """Consume one real application of a previously certified function."""
        require(len(args) == 1, "callback arity")
        obj, _, fields = yield self.force(args.pop())
        require(obj == ("rigid", FIN) and len(fields) == 3, "finite element")
        point = yield self.integer(fields[1])
        require(point < token[1], "outside certified interval")
        args.extend((self.unknown, _Cell(self.cells, token[2]), self.unknown))
        return ("rigid", INTRO)

    def specialize(self, name, levels, args):
        if name == FOLD and len(args) == 3:
            # The size is merely a hint. The checked body is free to visit
            # points in any order (including repeats), visit none, or depart
            # from the proposed range. A departure declines this certificate.
            count = yield self.integer(args[2])
            require(0 < count <= 32, "finite callback width")
            field = _Cell(self.cells, ("interval", count))
            element = _Cell(self.cells, ("rigid", FIN), (),
                            (self.unknown, field, self.unknown))
            fn = args[0]
            call = _Cell(self.cells, fn.expr, fn.env, (element, *fn.stack))
            bit = yield self.bit(call)
            args[0] = _Cell(self.cells, ("callback", count, bit))
        if name == PRODUCT and len(args) == 2:
            tag, _, stack = yield self.force(args[0])
            if isinstance(tag,tuple) and tag[0] == "interval" and not stack:
                # Only the right occurrence is split. Other occurrences of
                # the same abstract input retain their entire range. Thus no
                # correlation between two values is assumed. The body, not
                # a Python arithmetic operation, computes each result.
                decl = self.known[name]
                require(decl.tag == "def" and not decl.params, "finite operation")
                answer = None
                for i in range(tag[1]):
                    self.budget.tick()
                    point = _Cell(self.cells, ("number",i))
                    call = _Cell(self.cells, decl.value, (), (point,args[1]))
                    n = yield self.integer(call)
                    require(answer is None or n == answer, "varying observation")
                    answer = n
                require(answer is not None, "empty domain")
                args.clear()
                return ("number",answer)
        return None

def _signatures(p):
    """Only closed data and ordinary records can be observed."""
    r = p.raw
    for name, arity, heads, widths in (
            (("Fin",),1,[FIN],[2]), (("Decidable",),1,[INTRO],[2]),
            (("Bool",),0,[FALSE,TRUE],[0,0])):
        info = r.families.get(name)
        require(info is not None, "missing data family")
        spec, cs = info
        require(spec["numParams"] == arity and not spec["numIndices"]
                and spec["hasLargeElim"] and not spec["isK"] and not spec["isRec"]
                and spec["hasEta"] == bool(arity)
                and (not arity or spec["hasProjections"])
                and [c.name for c in cs] == heads and not p.known[name].params
                and [r.widths[c.name] for c in cs] == widths, "record signature")
        for c in cs:
            require(not p.known[c.name].params, "polymorphic constructor")
    fold = p.known.get(FOLD)
    require(fold is not None and fold.tag == "def" and not fold.params, "opaque fold")
    n = p.nf
    _, nat = p.literal(0)
    _, f = p.constant(FIN, ())
    dom,rest = n._function(f)
    require(dom == n._function(rest)[0] == nat, "finite coordinates")
    boolean,bt = p.constant(("Bool",), ())
    require(bt == n.make("Sort",p.zero.succ()), "boolean sort")
    _, d = p.constant(INTRO, ())
    dom,rest = n._function(d)
    require(dom == n.make("Sort",p.zero) and n._function(rest)[0] == boolean,
            "decision signature")


class _Trial(Pass):
    def __init__(self,*args):
        super().__init__(*args)
        self.keep_data = True
        self.witnesses = {}
        self.residues={}
        self.tables=False

    def _data_or_iterator(self, decl):
        return decl.name in (FOLD, ("magmaFin",))

    def _infer(self, expr, env, ctx=()):
        value, ty = yield super()._infer(expr, env, ctx)
        if env or self.raw.widths_expr[expr]:
            return value, ty
        x = expr
        for _ in range(3):
            node = self.raw.exprs[x]
            if node[0] != "app":
                return value, ty
            x = node[1]
        if self.raw.exprs[x] != ("const", FOLD, ()):
            return value, ty
        if expr in self.witnesses:
            return self.witnesses[expr], ty
        n = self.nf
        if not self.witnesses:
            _signatures(self)
        if ("magmaFin",) in self.known:
            from finite_table import _Table,equations
            if not self.tables:
                equations(self)
                self.tables=True
            calc=_Table(self)
        else:
            calc = _Finite(self.raw,self.known,self.budget,n.node_limit-len(n.nodes))
        try:
            _, result = _drive(calc.bit(calc.thunk(expr,())))
        finally:
            self.budget.peak_nodes=max(self.budget.peak_nodes,len(n.nodes)+calc.cells[1]+calc.reserved)
        del calc
        owner = self.raw.constructors.get(INTRO)
        require(owner == (("Decidable",),0) and self.raw.widths[INTRO] == 2,
                "decision structure")
        info,ctors=self.raw.families[owner[0]]
        require(len(ctors)==1 and info["hasEta"] and info["hasProjections"]
                and info["numParams"]==1 and not info["numIndices"]
                and not self.known[INTRO].params, "decision record")
        family,_=self.constant(owner[0],())
        require(n.nodes[ty][:2]==("App",family),"decision family")
        first,t=self.constant(result,())
        constructor,signature=self.constant(INTRO,())
        arg=n.nodes[ty][2]
        domain,_=n._function(n.instantiate(n._function(signature)[1],arg))
        require(t==domain and not n.need[first],"boolean field type")
        # The input was checked by super(). The same raw expression was
        # reduced transparently to a constructor with the observed first
        # field. The actual second field is projected from the original
        # value. No manufactured proof is installed.
        second=project(n,owner[0],1,value)
        view=n.apply_many(constructor,[arg,first,second])
        self.witnesses[expr]=view
        return view,ty


def retry(reader,known,budget,zero,decl,values):
    if (budget.pending_k or budget.pending_application or budget.abstracted
            or not budget.adaptive or decl.tag!="def" or decl.params or values):
        return None
    trial=_Trial(reader,known,budget,zero)
    try:
        _, target_kind = trial.infer(decl.annotation, ())
        require(trial.nf.sort(target_kind).zero, "nonproof definition")
        trial.check(decl,values)
        require(trial.witnesses and not (budget.pending_k or budget.pending_application
                or budget.abstracted or trial.nf.proof_step or trial.nf.active_beta), "guarded finite proof")
        return trial
    except (Reject,Decline):
        return None
    finally:
        budget.peak_nodes=max(budget.peak_nodes,len(trial.nf.nodes))
        budget.pending_k=budget.pending_application=budget.abstracted=False
        trial.nf.constant=None
