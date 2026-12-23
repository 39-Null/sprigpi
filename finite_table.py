"""Finite relational evaluation through a checked list-backed operation.

The fast path is a proof of concrete reductions, not an assumption about
the meaning of declarations with a particular spelling. Fresh variables
check the lookup, arithmetic and operation equations. Each table entry
used is read from the original list and checked at the actual modulus.
"""
from itertools import product
from circuit import _Cell
from finite import _Finite, FOLD, FIN, TRUE, FALSE
from kernel import Pass, _drive
from stream import require

BUILD, PROJECT = ("magmaFin",), ("Magma","op")
BEQ, MOD = ("Nat","beq"), ("Nat","mod")
CONS, NIL = ("List","cons"), ("List","nil")


def equations(owner):
    """Prove lookup for every valid index and the exact projected payload.

    No rule about an empty list is needed: verify the whole square before
    indexing and check every index bound. Compare arbitrary operands, not
    just the numbers present in the table.
    """
    s=Pass(owner.raw,owner.known,owner.budget,owner.zero)
    n=s.nf
    n.allow_suspension=True
    n.node_limit-=len(owner.nf.nodes)
    try:
        info=owner.raw.families.get(("List",))
        require(info is not None, "missing list type")
        spec,cs=info
        require(spec["numParams"]==1 and not spec["numIndices"] and spec["isRec"]
                and spec["hasLargeElim"] and not (spec["isK"] or spec["hasEta"])
                and [c.name for c in cs]==[NIL,CONS]
                and [owner.raw.widths[c.name] for c in cs]==[0,2], "list shape")
        for name in (BUILD,PROJECT,BEQ,MOD):
            decl=owner.known.get(name)
            require(decl is not None and decl.tag=="def", "unverified table operation")
        def sym(name,level=False):
            return s.constant(name,(s.zero,) if level else ())
        x,y,i,j,u,v,a,b,t=(n.make("V",k) for k in range(9))
        z,nat=s.literal(0)
        succ=lambda arg:n.apply(s.successor,arg)
        pi=lambda a,b:n.make("Pi",a,b)
        call=lambda fn,*args:n.apply_many(fn,args)
        add,ta=sym(("Nat","add"))
        mul,tm=sym(("Nat","mul"))
        mod,tr=sym(MOD)
        beq,te=sym(BEQ)
        true,bt=sym(TRUE)
        false,bf=sym(FALSE)
        require(ta==tm==tr==pi(nat,pi(nat,nat)) and bt==bf
                and te==pi(nat,pi(nat,bt)), "numeric signatures")
        require(call(add,x,z)==x and call(add,x,succ(y))==succ(call(add,x,y))
                and call(mul,x,z)==z
                and call(mul,x,succ(y))==call(add,call(mul,x,y),x),
                "unverified offsets")
        require(call(beq,z,z)==true and call(beq,succ(x),z)==false
                and call(beq,z,succ(y))==false
                and call(beq,succ(x),succ(y))==call(beq,x,y), "unverified equality")
        getter,_=sym(("List","get!Internal"),True)
        default,_=sym(("instInhabitedNat",))
        cons,_=sym(CONS,True)
        get=lambda xs,k:call(getter,nat,default,xs,k)
        one=call(cons,nat,x,y)
        require(get(one,z)==x and get(one,succ(i))==get(y,i),
                "unverified list access")
        build,_=sym(BUILD)
        proj,_=sym(PROJECT,True)
        mk,_=sym(FIN)
        carrier=call(build,x,y)
        lhs=call(proj,t,carrier,call(mk,a,i,u),call(mk,b,j,v))
        head,fields=n._spine(lhs)
        pos=call(add,call(mul,i,x),j)
        require(head==mk and len(fields)==3 and fields[1]==call(mod,get(y,pos),x),
                "unverified projection")
        require(not (s.budget.pending_application or s.budget.pending_k
                     or s.budget.abstracted or n.proof_step), "guarded tables")
    finally:
        s.budget.peak_nodes=max(s.budget.peak_nodes,len(owner.nf.nodes)+len(n.nodes))
        n.constant=None


class Axis:
    """An occurrence of a binder, distinguished even at equal widths."""
    __slots__=("width",)

    def __init__(self,width):
        self.width=width


def combine(budget,left,right,fn,reserve):
    """Evaluate pointwise, reusing a coordinate only for the same binder."""
    _,xs,us=left
    _,ys,vs=right
    axes=xs+tuple(k for k in ys if k not in xs)
    require(len(axes)<=2,"too many coordinates")
    def address(dims,point):
        k=0
        for axis in dims:
            k=k*axis.width+point[axes.index(axis)]
        return k
    size=1
    for axis in axes:
        size*=axis.width
    reserve(size)
    values=[]
    for p in product(*(range(k.width) for k in axes)):
        budget.tick()
        values.append(fn(us[address(xs,p)],vs[address(ys,p)]))
    return ("grid",axes,tuple(values))


class _Table(_Finite):
    """Uniform bits collapse. A varying one-dimensional predicate is
    indexed by the actual constructor supplied to its certified callback.
    """
    def __init__(self, owner):
        super().__init__(owner.raw,owner.known,owner.budget,
                         owner.nf.node_limit-len(owner.nf.nodes))
        self.owner=owner
        self.numbers={}

    def read(self, t):
        if t not in self.numbers:
            value=yield self.integer(t)
            require(len(self.numbers)<4096,"table numeral cache")
            self.numbers[t]=value
        return self.numbers[t]

    def coordinate(self,t):
        h,_,xs=yield self.force(t)
        if isinstance(h,tuple) and h[0]=="grid" and not xs:
            return h
        x=yield self.read(t)
        return ("grid",(),(x,))

    def element(self,t):
        h,_,xs=yield self.force(t)
        require(h==("rigid",FIN) and len(xs)==3,"element constructor")
        return (yield self.coordinate(xs[1]))

    def vector_bit(self, t, axis):
        from finite import INTRO
        h,_,fields=yield self.force(t)
        require(h==("rigid",INTRO) and len(fields)==3,"decision expected")
        bit,_,xs=yield self.force(fields[1])
        require(not xs,"decision application")
        if isinstance(bit,tuple) and bit[0]=="mask":
            require(bit[1]==(axis,) and len(bit[2])==axis.width,"dependent callback")
            return bit[2]
        require(bit in (("rigid",TRUE),("rigid",FALSE)),"decision expected")
        return (bit,)*axis.width

    def callback(self, token, args):
        from finite import INTRO
        require(len(args)==1,"table callback arity")
        h,_,fields=yield self.force(args.pop())
        require(h==("rigid",FIN) and len(fields)==3,"table callback element")
        point=yield self.read(fields[1])
        require(0<=point<token[1],"table callback range")
        args.extend((self.unknown,_Cell(self.cells,token[2][point]),self.unknown))
        return ("rigid",INTRO)

    def lookup_table(self, count, t):
        require(0<count<=40,"square width")
        # No formula for remainder is assumed. Check its actual body at
        # every distinct observed input. Memoization is local to this pass.
        decl=self.known[MOD]
        require(decl.tag=="def" and not decl.params,"opaque remainder")
        self.reserve(count*count)
        rows=[]
        for _ in range(count*count):
            self.budget.tick()
            h,_,xs=yield self.force(t)
            require(h==("rigid",CONS) and len(xs)==3,"missing entry")
            x=yield self.read(xs[1])
            key=count,x
            if key not in self.owner.residues:
                point=_Cell(self.cells,("number",x))
                modulus=_Cell(self.cells,("number",count))
                reduced=yield self.integer(_Cell(self.cells,decl.value,(),(modulus,point)))
                require(0<=reduced<count,"remainder out of bounds")
                self.owner.residues[key]=reduced
            rows.append(self.owner.residues[key])
            t=xs[0]
        h,_,xs=yield self.force(t)
        require(h==("rigid",NIL) and len(xs)==1,"extra entries")
        return ("table",count,tuple(rows))

    def specialize(self,name,levels,args):
        if name==FOLD and len(args)==3:
            count=yield self.read(args[2])
            require(0<count<=40,"table width")
            self.reserve(2*count)
            axis=Axis(count)
            field=_Cell(self.cells,("grid",(axis,),tuple(range(count))))
            arg=_Cell(self.cells,("rigid",FIN),(),(self.unknown,field,self.unknown))
            fn=args[0]
            bits=yield self.vector_bit(_Cell(self.cells,fn.expr,fn.env,(arg,*fn.stack)),axis)
            args[0]=_Cell(self.cells,("callback",count,bits))
        elif name==BUILD and len(args)==2:
            count=yield self.read(args.pop())
            return (yield self.lookup_table(count,args.pop()))
        elif name==PROJECT and len(args)==4:
            require(len(levels)==1 and self.raw.levels[levels[0]]==("zero",),
                    "polymorphic observation")
            args.pop()
            head,_,tail=yield self.force(args.pop())
            require(isinstance(head,tuple) and head[0]=="table" and not tail,"missing table")
            _,size,rows=head
            left=yield self.element(args.pop())
            right=yield self.element(args.pop())
            def select(i,j):
                require(0<=i<size and 0<=j<size,"table offset")
                return rows[i*size+j]
            field=combine(self.budget,left,right,select,self.reserve)
            args.extend((self.unknown,_Cell(self.cells,field),self.unknown))
            return ("rigid",FIN)
        elif name==BEQ and len(args)==2:
            left=yield self.coordinate(args.pop())
            right=yield self.coordinate(args.pop())
            def compare(x,y):
                return ("rigid",TRUE if x==y else FALSE)
            _,axes,values=combine(self.budget,left,right,compare,self.reserve)
            if all(x==values[0] for x in values):
                return values[0]
            return ("mask",axes,values)
        return None
