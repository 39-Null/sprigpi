"""A small, streaming reader for the dependent-function fragment of lean4export."""
from array import array as offsets
from collections.abc import Sequence
import json
import re
from typing import NamedTuple


class Decline(Exception):
    """Unsupported input or exhausted checking budget."""


class Reject(Exception):
    """A definite error in typing, the signature, or its wire representation."""


class Block(NamedTuple):
    spec: dict


class Declaration(NamedTuple):
    tag: str
    name: tuple
    params: tuple
    annotation: int
    value: int | None


def require(condition, message):
    if not condition:
        raise Decline(message)


def fields(obj, expected):
    require(isinstance(obj, dict) and obj.keys() == set(expected.split()), "record shape")


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "ambiguous record")
    return obj


# Reuse the strict decoder. A successful fast match is an entire UTF-8
# JSON object, consisting only of fixed ASCII tokens, three canonical
# unsigned decimal fields and optional JSON whitespace. No escapes or
# arbitrary text are allowed. Everything else uses the usual JSON path.
_strict_decode = json.JSONDecoder(object_pairs_hook=unique).decode
_uint = rb"(0|[1-9][0-9]{0,9})"
_app = re.compile(rb'\{"app": ?\{"arg": ?' + _uint + rb', ?"fn": ?' + _uint
                  + rb'\}, ?"ie": ?' + _uint + rb'\}\r?\n?')
_reverse_app = re.compile(rb'\{"ie": ?' + _uint + rb', ?"app": ?\{"fn": ?' + _uint
                          + rb', ?"arg": ?' + _uint + rb'\}\}\r?\n?')


def decode_record(raw):
    """Validate Unicode scalar values in every JSON string, including keys."""
    if type(raw) is bytes and len(raw) <= 80:
        if raw.startswith(b'{"app"'):
            m = _app.fullmatch(raw)
            if m:
                arg, fn, idx = m.groups()
                return {"app": {"arg": int(arg), "fn": int(fn)}, "ie": int(idx)}
        elif raw.startswith(b'{"ie"'):
            m = _reverse_app.fullmatch(raw)
            if m:
                idx, fn, arg = m.groups()
                return {"ie": int(idx), "app": {"fn": int(fn), "arg": int(arg)}}
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise Reject("invalid UTF-8 in JSON") from exc
    obj = _strict_decode(text)
    # Strict UTF-8 already excludes surrogates in the unescaped source.
    # json.loads combines escaped high/low pairs but retains unpaired halves.
    if "\\u" in text:
        pending = [obj]
        while pending:
            item = pending.pop()
            if isinstance(item, str):
                try:
                    item.encode("utf-8")
                except UnicodeEncodeError as exc:
                    raise Reject("unpaired surrogate in JSON string") from exc
            elif isinstance(item, dict):
                pending.extend(item)
                pending.extend(item.values())
            elif isinstance(item, list):
                pending.extend(item)
    return obj


def natural(n):
    require(type(n) is int and 0 <= n <= 2**31 - 1, "natural number out of scope")
    return n


def ref(items, index):
    require(natural(index) < len(items), "expected a prior node")
    return index


def array(items):
    require(isinstance(items, list), "expected array")
    return items


def header(obj):
    fields(obj, "meta")
    meta = obj["meta"]
    require(isinstance(meta, dict), "missing metadata")
    fmt = meta.get("format")
    require(isinstance(fmt, dict) and fmt.get("version") in ("3.1.0", "3.2.0"),
            "expected lean4export 3.1.0 or 3.2.0")


# The larger envelope is only for fixed-size pair nodes. Keep the
# earlier limits on all potentially variable-size retained structures.
MAX_RECORDS = 2_097_152
MAX_BYTES = 128 * 1024 * 1024
GENERAL_RECORDS = 524_288
GENERAL_BYTES = 32 * 1024 * 1024
MAX_ROW = 16 * 1024 * 1024


class InputLimits(NamedTuple):
    """Optional input envelope in records, total bytes and bytes per row."""
    records: int
    total: int
    row: int

    def validate(self):
        if any(type(n) is not int or not (0 < n < 2**63 - 1) for n in self):
            raise ValueError("expected positive integer input limits")
        return self


def defaults():
    return InputLimits(MAX_RECORDS, MAX_BYTES, min(MAX_ROW, MAX_BYTES))


def bounded_lines(stream, limits=None):
    """Read only up to the smaller remaining allowance, plus one byte."""
    limits = (defaults() if limits is None else limits).validate()
    readline = getattr(stream, "readline", None)
    if readline is None:
        yield from stream
        return
    remaining = limits.total
    while True:
        row = readline(min(remaining, limits.row) + 1)
        if not row:
            return
        yield row
        remaining -= len(row)
        require(remaining >= 0, "file budget")


class _Expressions(Sequence):
    """Store checked two-child forms in one word when their edges fit.

    Each short edge is either absolute 0..16383 or one of the previous
    16384 slots, encoded relative to the *new* node's full logical index.
    This also works when metadata re-inserts an older node. Other edges
    retain both unsigned 31-bit indices verbatim in the wide array.
    """
    _kinds = ("app", "lam", "forallE")
    _tags = {"app": 0, "lam": 1, "forallE": 2}
    _front = 4096

    def __init__(self):
        self.prefix = []
        self.words = offsets("I")
        self.wide = offsets("Q")
        self.other = []

    def __len__(self):
        return len(self.prefix) + len(self.words)

    def append(self, form):
        if len(self.prefix) < self._front:
            self.prefix.append(form)
            return
        tag = self._tags.get(form[0])
        if tag is None:
            # 11 + two-bit subtype + 28-bit payload. Large variable
            # indices never wrap; use the exact fallback in that case.
            if form[0] == "bvar" and 0 <= form[1] < 1 << 28:
                self.words.append(0xc0000000 | form[1])
            elif form[0] == "sort" and 0 <= form[1] < 1 << 28:
                self.words.append(0xd0000000 | form[1])
            else:
                require(len(self.other) < 1 << 28, "expression table budget")
                self.words.append(0xe0000000 | len(self.other))
                self.other.append(form)
            return
        a, b = form[1], form[2]
        pos = self._front + len(self.words)
        # A relative edge has code 16383 + (pos - child). Require
        # a prior slot before compressing; callers may also use the
        # container in isolation for tuples of full-width child ids.
        x = a if a < 16384 else 16383 + pos - a if a < pos else 32768
        y = b if b < 16384 else 16383 + pos - b if b < pos else 32768
        if x < 32768 and y < 32768:
            self.words.append((tag << 30) | (x << 15) | y)
        else:
            require(len(self.wide) < 1 << 28, "expression table budget")
            self.words.append(0xf0000000 | len(self.wide))
            self.wide.append((tag << 62) | (a << 31) | b)

    def extend(self, forms):
        for item in forms:
            self.append(item)

    def __getitem__(self, i):
        if isinstance(i, slice):
            return [self[k] for k in range(*i.indices(len(self)))]
        if i < 0:
            i += len(self)
            if i < 0:
                raise IndexError(i)
        if i < self._front:
            return self.prefix[i]
        value = self.words[i - self._front]
        tag = value >> 30
        if tag < 3:
            x, y = (value >> 15) & 32767, value & 32767
            a = x if x < 16384 else 16383 + i - x
            b = y if y < 16384 else 16383 + i - y
            return self._kinds[tag], a, b
        kind, payload = value >> 28, value & 0x0fffffff
        if kind == 12:
            return "bvar", payload
        if kind == 13:
            return "sort", payload
        if kind == 14:
            return self.other[payload]
        pair = self.wide[payload]
        return self._kinds[pair >> 62], (pair >> 31) & 0x7fffffff, pair & 0x7fffffff


class _ValidatedRows:
    """Small streams stay decoded. Store larger tails as exact framed bytes.

    Keep byte boundaries even if the caller supplies individual JSON values
    without line breaks. Duplicate keys, UTF-8 and literal checks have already
    run on these same bytes before the first declaration is examined.
    """
    def __init__(self):
        self.front = []
        self.ends = offsets("I")
        self.buffer = bytearray()

    def append(self, raw, obj, used):
        if len(self.front) < 512 and used <= 131072:
            self.front.append(obj)
        else:
            self.buffer.extend(raw)
            if self.ends.itemsize == 4 and len(self.buffer) >= 2**32:
                self.ends = offsets("Q", self.ends)
            self.ends.append(len(self.buffer))

    def __iter__(self):
        yield from self.front
        start = 0
        for end in self.ends:
            yield json.loads(self.buffer[start:end].decode("utf-8"))
            start = end


class Reader:
    """Names and levels reserve 0. Expression numbering starts at 0."""

    def __init__(self, limits=None):
        self.limits = (defaults() if limits is None else limits).validate()
        self.names = [()]
        self.levels = [("zero",)]
        self.exprs = _Expressions()
        # Most exported terms mention far fewer than 256 outer binders.
        # A large free variable promotes the entire column, never a value
        # truncated to the low byte. Widths are at most 2**31.
        self.widths_expr = offsets("B")
        self._width_limit = 255
        self.line = 0
        self.version = None
        self.families = {}
        self.recursors = {}
        self.constructors = {}
        self.widths = {}
        self.recursive_fields = {}
        self.function_fields = {}
        self.mutual = {}
        self.sort_identities = set()
        self.replay_identities = {}
        self.type_defaults = set()
        self.quotients = set()

    def name(self, index):
        return self.names[ref(self.names, index)]

    def add_name(self, tag, obj):
        require(tag in ("num", "str"), "name constructor")
        key = "i" if tag == "num" else "str"
        fields(obj, "pre " + key)
        atom = obj[key]
        if tag == "num":
            require(type(atom) is int and 0 <= atom < 2**32, "name numeral")
        else:
            require(isinstance(atom, str) and atom and "\0" not in atom, "name component")
        prefix = self.name(obj["pre"])
        require(len(prefix) < 48, "name depth limit")
        self.names.append(prefix + (atom,))

    def level(self, tag, obj):
        if tag == "param":
            return tag, self.name(obj)
        if tag == "succ":
            return tag, ref(self.levels, obj)
        if tag in ("max", "imax"):
            require(len(array(obj)) == 2, "level arity")
            return tag, ref(self.levels, obj[0]), ref(self.levels, obj[1])
        raise Decline("level constructor")

    def expr(self, tag, obj):
        def child(i):
            return ref(self.exprs, i)

        if tag == "byteArrayVal" and self.version == "3.2.0":
            return tag, obj
        if tag == "strVal":
            # Wire encoding has already been checked. A literal is
            # semantically relevant only when its node is reached.
            return tag, obj
        if tag == "natVal":
            require(isinstance(obj, str) and re.fullmatch(r"0|[1-9][0-9]*", obj),
                    "noncanonical natural literal")
            # Do not force an unused decimal node to allocate its unary form.
            return tag, obj
        if tag == "proj":
            fields(obj, "typeName idx struct")
            return tag, self.name(obj["typeName"]), natural(obj["idx"]), child(obj["struct"])
        if tag == "mdata":
            fields(obj, "expr data")
            require(isinstance(obj["data"], dict), "metadata map")
            return self.exprs[child(obj["expr"])]
        if tag == "bvar":
            return tag, natural(obj)
        if tag == "sort":
            return tag, ref(self.levels, obj)
        if tag == "const":
            fields(obj, "name us")
            return tag, self.name(obj["name"]), tuple(ref(self.levels, i) for i in array(obj["us"]))
        if tag == "app":
            fields(obj, "fn arg")
            return tag, child(obj["fn"]), child(obj["arg"])
        if tag in ("forallE", "lam"):
            fields(obj, "name type body binderInfo")
            self.name(obj["name"])
            require(obj["binderInfo"] in ("default", "implicit", "instImplicit", "strictImplicit"),
                    "binder annotation")
            return tag, child(obj["type"]), child(obj["body"])
        if tag == "letE":
            fields(obj, "name type value body nondep")
            self.name(obj["name"])
            require(type(obj["nondep"]) is bool, "let annotation")
            return tag, child(obj["type"]), child(obj["value"]), child(obj["body"])
        raise Decline("unsupported expression " + tag)

    def context_width(self, form):
        """Minimum number of ambient term binders for a raw DAG node.

        This is a syntactic upper bound on dependencies, before reduction.
        Domains and let right-hand sides are outside the new binder.
        Metadata is already transparent when appending the expression.
        """
        width = self.widths_expr
        kind, *args = form
        if kind in ("sort", "const", "natVal", "strVal", "byteArrayVal"):
            return 0
        if kind == "bvar":
            return args[0] + 1
        if kind == "proj":
            return width[args[2]]
        if kind == "app":
            return max(width[args[0]], width[args[1]])
        if kind in ("lam", "forallE"):
            return max(width[args[0]], width[args[1]] - 1)
        if kind == "letE":
            return max(width[args[0]], width[args[1]], width[args[2]] - 1)
        raise Decline("unsupported expression scope")

    def declaration(self, tag, obj, *, opaque_groups=None):
        common = "name type value levelParams all"
        if tag == "quot":
            from quotients import NAMES
            fields(obj, "name levelParams type kind")
            k = obj["kind"]
            require(isinstance(k, str) and k in NAMES, "unknown quotient form")
            tag = "quot:" + k
        elif tag == "axiom":
            fields(obj, "name type levelParams isUnsafe")
            require(obj["isUnsafe"] is False, "only safe axioms")
        elif tag == "def":
            fields(obj, common + " safety hints")
            require(obj["safety"] in ("safe", "unsafe", "partial"), "unsupported safety tag")
            if obj["safety"] != "safe":
                tag = "untrusted"
            hints = obj["hints"]
            if isinstance(hints, dict):
                fields(hints, "regular")
                natural(hints["regular"])
            else:
                require(hints in ("abbrev", "opaque"), "reducibility hint")
        elif tag == "thm":
            fields(obj, common)
        elif tag == "opaque":
            fields(obj, common + " isUnsafe")
            require(obj["isUnsafe"] is False, "only safe opaque declarations")
        else:
            raise Decline("unsupported declaration " + tag)
        name = self.name(obj["name"])
        # The root Name is a legitimate constant name, not a missing
        # declaration or a shorthand for a built-in. Safe definitions
        # use the same lookup, freshness and type checks at this key.
        require(name or tag == "def", "anonymous declaration")
        group = tuple(self.name(i) for i in array(obj.get("all", [])))
        params = tuple(self.name(i) for i in array(obj["levelParams"]))
        require(len(params) <= 128 and all(params), "universe binder limit or anonymous binder")
        if len(set(params)) != len(params):
            raise Reject("duplicate universe binder")
        if len(group) > 1:
            # Metadata does not introduce any names. Every member is still
            # checked in stream order with only earlier declarations visible.
            # No recursive hypotheses, transparent values or forward
            # references are installed by this bookkeeping.
            require(opaque_groups is not None and tag == "opaque" and not params
                    and len(group) <= 512 and all(group) and name in group
                    and len(set(group)) == len(group), "unsupported opaque declaration group")
            if name not in opaque_groups:
                require(opaque_groups.keys().isdisjoint(group), "overlapping opaque groups")
                state = group, set(group)
                for member in group:
                    opaque_groups[member] = state
            ordered, missing = opaque_groups[name]
            require(ordered == group and name in missing, "inconsistent opaque group")
            missing.remove(name)
            if not missing:
                for member in group:
                    del opaque_groups[member]
        else:
            require(group in ((), (name,)), "unexpected declaration group")
            require(opaque_groups is None or name not in opaque_groups,
                    "missing opaque group membership")
        body = None if tag == "axiom" or tag.startswith("quot:") else ref(self.exprs, obj["value"])
        return Declaration(tag, name, params, ref(self.exprs, obj["type"]), body)

    def validated(self, stream):
        """Decode and validate exact wire records under all three limits."""
        used = general_size = general_count = 0
        for self.line, raw in enumerate(bounded_lines(stream, self.limits), 1):
            used += len(raw)
            require(self.line <= self.limits.records and used <= self.limits.total,
                    "file budget")
            require(len(raw) <= self.limits.row, "row budget")
            obj = decode_record(raw)
            # Only these three two-key structures can consume the
            # expanded allowance. They must pass the ordinary checks
            # below before being retained, incl. binder name and flags.
            # A record that fails those checks never enters the graph.
            if not (self.line > 1 and isinstance(obj, dict) and len(obj) == 2
                    and "ie" in obj and ("app" in obj or "lam" in obj or "forallE" in obj)):
                general_count += 1
                general_size += len(raw)
                require(general_count <= GENERAL_RECORDS and general_size <= GENERAL_BYTES,
                        "variable record budget")
            if self.line == 1:
                header(obj)
                self.version = obj["meta"]["format"]["version"]
                continue
            require(isinstance(obj, dict) and len(obj) in (1, 2), "unknown record")
            if "ie" in obj and "byteArrayVal" in obj and self.version == "3.2.0":
                raw_bytes = obj["byteArrayVal"]
                if (not isinstance(raw_bytes, str) or len(raw_bytes) % 2 or
                        re.search("[^0-9a-f]", raw_bytes)):
                    raise Reject("invalid lowercase hexadecimal byte literal")
            if "ie" in obj and "strVal" in obj:
                # U+0000 is a scalar. Keep embedded NULs in the literal,
                # exactly as other characters in the decoded JSON string.
                if not isinstance(obj["strVal"], str):
                    raise Reject("invalid string literal")
            yield raw, obj, used

    def records(self, stream):
        """Compatibility snapshot for callers that need to revisit rows."""
        rows = _ValidatedRows()
        for raw, obj, used in self.validated(stream):
            rows.append(raw, obj, used)
        return rows

    def read(self, stream):
        yield from self.declarations(self.records(stream))

    def declarations(self, rows):
        count = 0
        opaque_groups = {}
        for self.line, obj in enumerate(rows, 2):
            if len(obj) == 1:
                count += 1
                if "inductive" in obj:
                    yield Block(obj["inductive"])
                else:
                    yield self.declaration(*next(iter(obj.items())), opaque_groups=opaque_groups)
                continue
            if len(obj) == 2 and "ie" in obj and "app" in obj:
                # Already structurally validated by validated(). Preserve
                # the same reference order as expr() and exact key set.
                idx = natural(obj["ie"])
                require(idx == len(self.exprs), "nonsequential expression")
                app = obj["app"]
                require(isinstance(app, dict) and len(app) == 2 and
                        "fn" in app and "arg" in app, "record shape")
                fn = natural(app["fn"])
                require(fn < idx, "expected a prior node")
                arg = natural(app["arg"])
                require(arg < idx, "expected a prior node")
                widths = self.widths_expr
                widths.append(max(widths[fn], widths[arg]))
                self.exprs.append(("app", fn, arg))
                continue
            kinds = obj.keys() & {"in", "ie", "il"}
            require(len(kinds) == 1, "unknown node index")
            key = kinds.pop()
            idx = natural(obj.pop(key))
            tag, data = next(iter(obj.items()))
            if key == "in":
                require(idx == len(self.names), "nonsequential name")
                self.add_name(tag, data)
            elif key == "il":
                require(idx == len(self.levels), "nonsequential level")
                self.levels.append(self.level(tag, data))
            else:
                require(idx == len(self.exprs), "nonsequential expression")
                form = self.expr(tag, data)
                width = self.context_width(form)
                if width > self._width_limit:
                    self.widths_expr = offsets("I", self.widths_expr)
                    self._width_limit = 2**31
                self.widths_expr.append(width)
                self.exprs.append(form)
        require(not opaque_groups, "incomplete opaque groups")
        require(count, "no declarations")
