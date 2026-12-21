"""A small, streaming reader for the dependent-function fragment of lean4export."""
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


def decode_record(raw):
    """Validate Unicode scalar values in every JSON string, including keys."""
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise Reject("invalid UTF-8 in JSON") from exc
    obj = json.loads(text, object_pairs_hook=unique)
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


class Reader:
    """Names and levels reserve 0. Expression numbering starts at 0."""

    def __init__(self):
        self.names = [()]
        self.levels = [("zero",)]
        self.exprs = []
        self.line = 0
        self.version = None
        self.families = {}
        self.recursors = {}
        self.constructors = {}
        self.widths = {}
        self.recursive_fields = {}
        self.sort_identities = set()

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

    def declaration(self, tag, obj):
        common = "name type value levelParams all"
        if tag == "axiom":
            fields(obj, "name type levelParams isUnsafe")
            require(obj["isUnsafe"] is False, "only safe axioms")
        elif tag == "def":
            fields(obj, common + " safety hints")
            require(obj["safety"] == "safe", "only total safe definitions")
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
        require(name, "anonymous declaration")
        group = tuple(self.name(i) for i in array(obj.get("all", [])))
        require(group in ((), (name,)), "mutual declarations")
        params = tuple(self.name(i) for i in array(obj["levelParams"]))
        require(len(params) <= 6 and all(params), "universe binder limit or anonymous binder")
        if len(set(params)) != len(params):
            raise Reject("duplicate universe binder")
        body = None if tag == "axiom" else ref(self.exprs, obj["value"])
        return Declaration(tag, name, params, ref(self.exprs, obj["type"]), body)

    def records(self, stream):
        """Check wire syntax throughout the bounded file before semantic checking.

        An unsupported dependency does not hide malformed literal encodings
        later in the stream. Discarding a JSON object here never implies that
        the corresponding expression has been type checked.
        """
        used, rows = 0, []

        for self.line, raw in enumerate(stream, 1):
            used += len(raw)
            require(self.line <= 30_000 and used <= 4_000_000, "file budget")
            obj = decode_record(raw)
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
                if not isinstance(obj["strVal"], str) or chr(0) in obj["strVal"]:
                    raise Reject("invalid string literal")
            rows.append(obj)
        return rows

    def read(self, stream):
        count = 0
        for self.line, obj in enumerate(self.records(stream), 2):
            if len(obj) == 1:
                count += 1
                if "inductive" in obj:
                    yield Block(obj["inductive"])
                else:
                    yield self.declaration(*next(iter(obj.items())))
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
                self.exprs.append(self.expr(tag, data))
        require(count, "no declarations")
