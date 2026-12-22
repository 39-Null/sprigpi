"""Independently generated examples of pointwise inductive fields."""
from io import BytesIO
import unittest

from kernel import Normal, Budget
from sprigpi import decide
from test_sprigpi import Example
from test_conversion import transport
from test_families import install
from test_recursor import Block, bind, app, lam, pi, translate, choice


def indexed_tree(depth, variant="ok"):
    """G : Prop -> Type, with a child at each possible index."""
    b = Block("G")
    e = b.e
    b.spec.update(type=e.pi(e.prop, e.type), numIndices=1, isRec=True)
    b.rec.update(numIndices=1)
    g = e.const(b.name)
    base = [("i", e.prop)]
    leaves = pi("j", e.prop, app(g, "j"))
    fields = base + [("xs", leaves)]
    leaf = e.const(b.constructor("leaf", [], base, app(g, "i")))
    branch = e.const(b.constructor("branch", [], fields, app(g, "i")))
    major = base + [("x", app(g, "i"))]
    ih = pi("j", e.prop, app("m", "j", app("xs", "j")))
    minor = bind(fields + [("ih", ih)], app("m", "i", app(branch, "i", "xs")))
    prefix = [("m", bind(major, b.out)), ("z", bind(base, app("m", "i", app(leaf, "i")))),
              ("s", minor)]
    b.rec["type"] = translate(e, bind(prefix + major, app("m", "i", "x")))
    b.rule(0, bind(prefix + base, app("z", "i"), lam))
    rec = app(e.const(b.rec_name, b.w), "m", "z", "s")
    index = "i" if variant == "index" else "j"
    call = lam("j", e.prop, app(rec, index, app("xs", "j")))
    b.rule(1, bind(prefix + fields, app("s", "i", "xs", call), lam))
    install(b)
    # The parent index is False. Each induction hypothesis must use
    # the child's index instead. The leaf motive returns that index.
    bottom = pi("P", e.prop, "P")
    top = pi("P", e.prop, pi("x", "P", "P"))
    tree = leaf
    for i in range(depth):
        x = "x" + str(i)
        tree = lam(x, e.prop, app(branch, x, tree))
    motive = bind(major, e.prop, lam)
    step = bind(fields + [("ih", pi("j", e.prop, e.prop))], app("ih", top), lam)
    goal = app(e.const(b.rec_name, e.one), motive, lam("i", e.prop, "i"), step,
               bottom, app(tree, bottom))
    proof = e.type if variant == "proof" else translate(e, lam("P", e.prop, lam("x", "P", "x")))
    e.decl("test", translate(e, goal), proof)
    return e


def multiple_fields(wrong=False):
    """A direct field followed by a dependent two-argument child."""
    b = Block("Rose")
    e = b.e
    b.spec.update(type=e.type, isRec=True)
    t = e.const(b.name)
    z = e.const(b.constructor("leaf", [], [], t))
    extra = [("P", e.prop), ("p", "P")]
    fields = [("l", t), ("r", bind(extra, t))]
    s = e.const(b.constructor("step", [], fields, t))
    ihs = [("direct", app("m", "l")), ("pointwise", bind(extra, app("m", app("r", "P", "p"))))]
    minor = bind(fields + ihs, app("m", app(s, "l", "r")))
    prefix = [("m", pi("x", t, b.out)), ("z", app("m", z)), ("s", minor)]
    b.rec["type"] = translate(e, bind(prefix + [("x", t)], app("m", "x")))
    rec = app(e.const(b.rec_name, b.w), "m", "z", "s")
    b.rule(0, bind(prefix, "z", lam))
    via = "l" if wrong else app("r", "P", "p")
    call = bind(extra, app(rec, via), lam)
    b.rule(1, bind(prefix + fields, app("s", "l", "r", app(rec, "l"), call), lam))
    install(b)
    p = pi("Q", e.prop, pi("q", "Q", "Q"))
    witness = lam("Q", e.prop, lam("q", "Q", "q"))
    hs = [("x", e.type), ("f", bind(extra, e.type))]
    step = bind(fields + hs, app("f", p, witness), lam)
    tree = app(s, z, bind(extra, z, lam))
    value = app(e.const(b.rec_name, e.level("succ", e.one)), lam("u", t, e.type), e.prop, step, tree)
    e.decl("computed", translate(e, value), translate(e, p))
    return e


def repeated_records(height=1, data=False, disable_eta=False):
    """At each level store two copies of the preceding type."""
    e = Example()
    prev = None
    if data:
        d = e.name("D")
        e.rows.append(dict(axiom=dict(name=d, type=e.type, levelParams=[], isUnsafe=False)))
        data_type = e.prop if data == "sort" else e.const(d)
    for level in range(height):
        title = "Record" + str(level)
        b = Block(title)
        b.e = e
        b.name = e.name(title)
        b.rec_name = b.child("rec")
        b.motive = e.name("u")
        b.out = e.expr("sort", e.level("param", b.motive))
        b.spec.update(name=b.name, all=[b.name], type=e.type, hasProjections=True,
                      hasEta=not disable_eta)
        b.rec.update(name=b.rec_name, all=[b.name], levelParams=[b.motive])
        t = e.const(b.name)
        fields = [("x", prev), ("y", prev)] if level else ([("x", data_type)] if data else [])
        names = [n for n, _ in fields]
        mk = e.const(b.constructor("mk", [], fields, t))
        prefix = [("m", pi("r", t, b.out)), ("s", bind(fields, app("m", app(mk, *names))))]
        b.rec["type"] = translate(e, bind(prefix + [("r", t)], app("m", "r")))
        b.rule(0, bind(prefix + fields, app("s", *names), lam))
        install(b)
        prev = t
    return transport(e, [("Q", pi("r", prev, e.prop)), ("a", prev), ("b", prev)],
                     app("Q", "a"), app("Q", "b"))


class FunctionalFields(unittest.TestCase):
    def check(self, e, code):
        actual, msg = decide(BytesIO(e.bytes()))
        self.assertEqual(actual, code, msg)

    def test_child_index(self):
        for n in (1, 2, 5, 10):
            self.check(indexed_tree(n), 0)
            self.check(indexed_tree(n, "proof"), 1)

    def test_wrong_child_index_declines(self):
        self.check(indexed_tree(2, "index"), 2)

    def test_shifted_nested_binders(self):
        self.check(multiple_fields(), 0)
        self.check(multiple_fields(True), 2)

    def test_structural_unit_dag(self):
        for height in (1, 2, 9, 22):
            self.check(repeated_records(height), 0)

    def test_data_field_and_disabled_eta(self):
        self.check(repeated_records(1, data=True), 1)
        self.check(repeated_records(1, disable_eta=True), 1)
        self.check(repeated_records(1, data="sort"), 2)

    def test_wrong_unindexed_result(self):
        b = choice()
        b.rec["rules"][0]["rhs"] = b.rec["rules"][1]["rhs"]
        self.check(install(b), 1)

    def test_equivalent_unrecognized_rule(self):
        b = choice()
        e = b.e
        rule = b.rec["rules"][0]
        t = e.const(b.name)
        x, y = (e.const(c["name"]) for c in b.ctors)
        prefix = [("m", pi("x", t, b.out)), ("a", app("m", x)), ("b", app("m", y))]
        ident = lam("y", app("m", x), "y")
        rule["rhs"] = translate(e, bind(prefix, app(ident, "a"), lam))
        self.check(install(b), 2)

    def test_omitting_replacement_still_weakens(self):
        nf = Normal(Budget())
        x, y, z = [nf.make("V", i) for i in (0, 1, 2)]
        body = nf.make("App", z, y)
        for v in (x, y, z):
            self.assertEqual(nf.instantiate(body, v), nf.make("App", y, x))
        self.assertIn((body, 0, -1, None), nf.edits)

    def test_support_fallback(self):
        nf = Normal(Budget())
        term = nf.make("V", 151)
        repl = nf.make("Rigid", ("C",), ())
        self.assertEqual(nf.edit(term, 151, -1, repl), repl)
        self.assertEqual(nf.edit(term, 150, -1, repl), nf.make("V", 150))

