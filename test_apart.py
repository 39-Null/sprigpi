"""Generated, private tests of the distinct-index trial."""
from io import BytesIO
import unittest
from unittest.mock import patch

from sprigpi import decide
from test_families import install
from test_recursor import Block, app, bind, choice, lam, pi, relation, translate
from test_scope import suspended


def axiom(e, name, ty):
    k = e.name(name)
    e.rows.append(dict(axiom=dict(name=k, type=translate(e,ty), levelParams=[], isUnsafe=False)))
    return e.const(k)


def palette():
    eq = relation(True)
    e = install(eq)
    with patch('test_recursor.Example',return_value=e):
        c = choice()
    install(c)
    return eq, e.const(c.name), e.const(c.ctors[1]['name'])


def carrier(e, record=False):
    with patch('test_recursor.Example',return_value=e):
        b = Block("Envelope" if not record else "Bundle")
    params = [("A", e.type)] + ([("B", e.type)] if record else [])
    count = len(params)
    b.spec.update(numParams=count, type=translate(e,bind(params,e.type)),
                  hasProjections=record,hasEta=record)
    b.rec.update(numParams=count)
    names = [p[0] for p in params]
    result = app(e.const(b.name), *names)
    fs = [('a','A')] + ([('b','B')] if record else [])
    filled = e.const(b.constructor('filled',params,fs,result))
    mk = app(filled,*names,*(f[0] for f in fs))
    prefix = params + [('m',pi('x',result,b.out)),('full',bind(fs,app('m',mk)))]
    if not record:
        empty = e.const(b.constructor('void',params,[],result))
        prefix.append(('blank',app('m',app(empty,*names))))
    b.rec['type'] = translate(e,bind(prefix + [('x',result)],app('m','x')))
    b.rule(0,bind(prefix+fs,app('full',*(f[0] for f in fs)),lam))
    if not record:
        b.rule(1,bind(prefix,'blank',lam))
    install(b)
    return e.const(b.name),filled


def closed(depth=1, same=False):
    b, t, u = palette()
    e = b.e
    old_name = e.name
    with patch('test_recursor.Example',return_value=e), patch.object(
            e,'name',side_effect=lambda s: old_name('Alt' if s=='At' else s)):
        other = relation(True)
    install(other)
    wrap, fill = carrier(e)
    eq = e.const(b.name,e.one)
    alt = e.const(other.name,e.one)
    index = app(wrap,e.prop)
    def payload(rel):
        ty = app(rel,t,u,u)
        for _ in range(depth):
            ty = pi('a',t,ty)
        return app(fill,e.prop,ty)
    x,y = payload(eq),payload(eq if same else alt)
    major = axiom(e,'premise',app(eq,index,x,y))
    motive = lam('i',index,lam('pr',app(eq,index,x,'i'),t))
    elim = app(e.const(b.rec_name,e.one,e.one),index,x,motive,u,y,major)
    goal = translate(e,app(eq,t,elim,u))
    proof = translate(e,app(e.const(b.ctors[0]['name'],e.one),t,u))
    e.decl('answer',goal,proof,tag='thm')
    return e.bytes()


def open_case(record=False, same=False):
    b, t, u = palette()
    e = b.e
    rel = e.const(b.name,e.one)
    fn = pi('z',t,t)
    ident = lam('z',t,'z')
    cap = lam('z',t,'z' if same else 'c')
    proposition = app(rel,t,u,u)
    evidence = app(e.const(b.ctors[0]['name'],e.one),t,u)
    # A nested valid but unresolved recursor ensures the original
    # global guard remains set through this declaration.
    prefix = [('a',t),('b',t),('h',app(rel,t,'a','b'))]
    motive = lam('y',t,lam('p',app(rel,t,'a','y'),t))
    call = app(e.const(b.rec_name,e.one,e.one),t,'a',motive,u,'b','h')
    parked = bind(prefix,call,lam)
    domain = bind(prefix,t)
    if record:
        pair, mk = carrier(e,True)
        data = app(pair,t,fn)
        x,y = app(mk,t,fn,u,cap),app(mk,t,fn,u,ident)
        need = axiom(e,'need',pi('c',t,pi('p',app(rel,data,x,y),proposition)))
        arg = app(e.const(b.ctors[0]['name'],e.one),data,y)
        val = lam('c',t,app(need,'c',arg))
        goal = pi('c',t,proposition)
    else:
        proof = axiom(e,'proof',pi('c',t,app(rel,fn,cap,ident)))
        l2 = e.level('succ',e.one)
        l3 = e.level('succ',l2)
        motive = lam('i',fn,lam('p',app(rel,fn,cap,'i'),e.expr('sort',l2)))
        cast = app(e.const(b.rec_name,l3,e.one),fn,cap,motive,e.type,ident,app(proof,'c'))
        f = axiom(e,'family',pi('c',t,cast))
        bad = pi('c',t,app(f,'c'))
        goal = pi('k',bad,proposition)
        val = lam('k',bad,evidence)
    # Check the parked function first, in a dependent argument.
    goal = pi('g',app(lam('ignore',domain,t),parked),goal)
    val = lam('g',t,val)
    e.decl('conclusion',translate(e,goal),translate(e,val),tag='thm')
    return e.bytes()


class ApartTests(unittest.TestCase):
    def check_pair(self, build):
        for same in (False, True):
            value = build(same)
            code, reason = decide(BytesIO(value))
            self.assertEqual(code, 0 if same else 1, reason)
            if not same:
                self.assertIn("certified disjoint data",reason)
            with patch("apart.replay",return_value=False):
                baseline, _ = decide(BytesIO(value))
                self.assertEqual(baseline, 0 if same else 2)

    def test_payload_constructor(self):
        for depth in (0,1,3,7,8):
            self.check_pair(lambda same: closed(depth,same))

    def test_telescope_outside_bound(self):
        for depth in (9,12,20):
            self.assertEqual(decide(BytesIO(closed(depth)))[0],2)
            self.assertEqual(decide(BytesIO(closed(depth,True)))[0],0)

    def test_captured_variable(self):
        self.check_pair(lambda same: open_case(False,same))

    def test_eta_second_field(self):
        self.check_pair(lambda same: open_case(True,same))

    def test_replay_cannot_authorize_validity(self):
        # Successful replay alone (without the private certificate)
        # must not yield either a rejection or an acceptance.
        from kernel import Pass
        original = Pass.check
        def success(run, decl, values):
            if not run.prove_apart:
                return original(run,decl,values)
        with patch.object(Pass,'check',success):
            self.assertEqual(decide(BytesIO(closed()))[0],2)

    def test_partial_replay_is_inconclusive(self):
        from kernel import Pass
        from stream import Decline, Reject
        original = Pass.check
        for exc in (Reject, Decline, RecursionError):
            def stop(run, decl, values):
                if run.prove_apart:
                    raise exc("inconclusive")
                return original(run,decl,values)
            with patch.object(Pass,'check',stop):
                self.assertEqual(decide(BytesIO(open_case(True)))[0],2)

    def test_abstract_or_pending_cannot_certify(self):
        from kernel import Pass
        original = Pass.check
        for attr in ("pending_application", "abstracted"):
            def guard(run, decl, values):
                if run.prove_apart:
                    setattr(run.budget,attr,True)
                return original(run,decl,values)
            with patch.object(Pass,'check',guard):
                self.assertEqual(decide(BytesIO(closed()))[0],2)

    def test_an_ordinary_guard_remains_inconclusive(self):
        e, body, good, bad = suspended()
        e.decl("alias",good,body)
        e.decl("bad",bad,body)
        self.assertEqual(decide(BytesIO(e.bytes()))[0],2)

    def test_no_budget_reset(self):
        from kernel import Pass
        original = Pass.check
        spent = []
        def watch(run, decl, values):
            if run.prove_apart:
                spent.append(run.budget.steps)
            return original(run,decl,values)
        raw = closed()
        with patch.object(Pass,'check',watch):
            self.assertEqual(decide(BytesIO(raw))[0],1)
        self.assertEqual(len(spent),1)
        self.assertGreater(spent[0],0)
        self.assertEqual(decide(BytesIO(raw),limit=spent[0]+1)[0],2)

    def test_renamed_sources(self):
        for blob in (closed(),open_case(True),open_case(False)):
            renamed = blob
            for i, name in enumerate([b'At',b'Alt',b'Envelope',b'Direction',b'Bundle']):
                renamed = renamed.replace(b'"str":"'+name+b'"',b'"str":"Fresh'+str(i).encode()+b'"')
            self.assertEqual(decide(BytesIO(renamed))[0],1)
