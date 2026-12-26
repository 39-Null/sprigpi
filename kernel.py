"""Type synthesis and strongly normalized terms for SprigPi."""

from functools import lru_cache
from weakref import proxy

from levels import Level, regions, simultaneous
from stream import Decline, Reject, require
from reductions import compare_fields, field_type, project, reduce_app


class _Depth(Decline):
    pass

def _drive(first):
    """Run nested structural traversals without growing the Python call stack.

    Each suspended frame requests its next child in source order. Only a
    completed child can send a result back into a parent. A failed child
    aborts the entire traversal without memoizing an incomplete derivation.
    """
    stack = [first]
    reply = None
    while stack:
        try:
            child = stack[-1].send(reply)
        except StopIteration as done:
            stack.pop()
            reply = done.value
        else:
            if len(stack)>=16384:
                raise _Depth("structural depth budget")
            stack.append(child)
            reply = None
    return reply


class _Runs:
    """Lossless encoding used only for unusually long typing contexts.

    Each slot stores a domain and an optional assignment in its own prefix.
    Equal consecutive slots need only a repeat count. Lookup still returns
    the original slot and weakening still uses the *logical* variable index.
    """
    __slots__ = ("runs", "depth")

    def __init__(self, runs, depth):
        self.runs, self.depth = runs, depth

    def __hash__(self):
        return hash(self.runs)

    def __eq__(self, other):
        return isinstance(other, _Runs) and self.runs == other.runs

    def __len__(self):
        return self.depth

    def __getitem__(self, index):
        # Variable lookup counts backwards from the rightmost binder.
        if index >= 0 or index < -self.depth:
            raise Decline("invalid compressed lookup")
        for slot, count in reversed(self.runs):
            index += count
            if index >= 0:
                return slot
        raise Decline("inconsistent compressed depth")


def _extend(ctx, slot):
    if len(ctx) < 96:
        return ctx + (slot,)
    if isinstance(ctx, _Runs):
        runs = ctx.runs
    else:
        # The first 96 slots were stored verbatim.
        from itertools import groupby
        runs = tuple((k, sum(1 for _ in xs)) for k, xs in groupby(ctx))
    if runs[-1][0] == slot:
        runs = runs[:-1] + ((slot, runs[-1][1] + 1),)
    else:
        runs += ((slot, 1),)
    return _Runs(runs, len(ctx) + 1)


class Budget:
    def __init__(self, limit=400_000):
        self.steps = 0
        self.adaptive = limit is None
        self.limit = 400_000 if self.adaptive else limit
        self.declarations = 0
        self.regions = 0
        self.peak_nodes = 0
        self.pending_k = False
        self.pending_application = False
        self.abstracted = False
        self.saw_closed_list = False

    @property
    def pending_application(self):
        return self._pending

    @pending_application.setter
    def pending_application(self, value):
        # A generic guard, including a restored guard, has no provenance.
        self._pending = value
        self.delays = None if value else ()

    def delay(self, arena, term):
        self._pending = True
        # Keep only enough information for one closed fold and its
        # dependent history. Do not retain an arena or any of its nodes.
        self.delays = (self.delays + ((arena, term),)
                       if self.delays is not None and len(self.delays) < 2 else None)

    def completed_run(self, count):
        # One high-water allowance for replaying completed open folds.
        # Repeated computations cannot accumulate credit. Fixed budgets
        # and the global adaptive ceiling are unchanged.
        if self.adaptive:
            self.limit = max(self.limit, min(4_000_000, count * 256))

    def tick(self):
        self.steps += 1
        if self.steps > self.limit:
            # Reconsider the allowance only at a boundary, and only for
            # completed declarations. Raw line count, partial declarations,
            # and repeated failed attempts never grant additional work.
            if self.adaptive and self.declarations >= 256:
                extended = min(4_000_000, self.declarations * 2048)
                if self.steps <= extended:
                    self.limit = extended
                    return
            raise Decline("work budget")


def _edit_key(term, cutoff, shift, replacement):
    """Compact the most frequent substitution entries, losslessly.

    The packed subset has a fixed shift (-1), an unlimited high field
    for the cutoff and two *checked* 16-bit term ids. All other edits,
    including pure renamings, retain their four-tuple keys. Tuples cannot
    alias integers. No decision depends on a hash or a truncated id.
    """
    if (shift == -1 and replacement is not None and 0 <= term < 65536
            and 0 <= replacement < 65536 and cutoff >= 0):
        return (cutoff << 32) | (replacement << 16) | term
    return term, cutoff, shift, replacement


class _NormalLimit(Decline):
    """Only the per-arena ceiling. The file-wide work limit is separate."""


class Normal:
    """Interned normal forms in one universe region.

    A node uses only integers for its children. 'need' is the minimum context
    length for an open term. It lets weakening and substitution skip closed
    subterms even under arbitrarily many surrounding binders.
    """
    node_limit = 65_536

    def __init__(self, budget):
        self.budget = budget
        self.arena = object()
        self.ids = {}
        self.nodes = []
        self.need = []
        self.heads = []
        self.lengths = []
        self.support = []
        self.edits = {}
        self.lifts = {}
        self.multi = {}
        self.apps = {}
        self.split_cache = {}
        self.rigid_types = {}
        self.unit_types = {}
        self.proof_step = False
        self.allow_suspension = False
        self.scalar_retry = False
        self.active_beta = set()
        self.literal_pass = None
        self.raw = None

    def make(self, kind, *args):
        self.budget.tick()
        data = (kind, *args)
        if data in self.ids:
            return self.ids[data]
        if kind == "V":
            need = args[0] + 1
        elif kind in ("Pi", "Lam"):
            need = max(self.need[args[0]], self.need[args[1]] - 1)
        elif kind == "App":
            need = max(self.need[args[0]], self.need[args[1]])
        elif kind == "NatRun" or (kind in ("History", "Shift") and isinstance(args[-1], tuple)):
            # Unary shifts always have a closed major. The countdown
            # plan can carry a free tail in its original numeral.
            need = self.need[args[1]]
        elif kind == "Proj":
            need = self.need[args[2]]
        else:  # Sort or a closed rigid constant
            need = 0
        index = len(self.nodes)
        if index >= self.node_limit:
            raise _NormalLimit("normal term budget")
        self.ids[data] = index
        self.nodes.append(data)
        self.need.append(need)
        # A persistent index into an interned spine avoids rescanning every
        # prefix when no reduction can apply. Leave delayed heads alone.
        self.heads.append(self.heads[args[0]] if kind == "App" else index)
        self.lengths.append(self.lengths[args[0]] + 1 if kind == "App" else 0)
        # Track de Bruijn support without allocating an unbounded bit set.
        # Beyond 128 slots, -1 means "possibly any index". Arithmetic
        # right shift keeps this conservative through binder removal.
        if not need:
            mask = 0
        elif need > 128:
            mask = -1
        elif kind == "V":
            mask = 1 << args[0]
        elif kind in ("Pi", "Lam"):
            mask = self.support[args[0]] | (self.support[args[1]] >> 1)
        elif kind == "App":
            mask = self.support[args[0]] | self.support[args[1]]
        elif kind in ("NatRun", "History", "Shift"):
            mask = self.support[args[1]]
        elif kind == "Proj":
            mask = self.support[args[2]]
        else:
            mask = -1
        self.support.append(mask)
        return index

    def _known_app(self, fn, arg):
        """Reuse a neutral saturation in this arena, never skip a redex.

        A simultaneous or single edit has visited both children under
        the current substitution and charged that edit already. For a
        local head, rigid constant or checked recursor prefix, the only
        possible result of applying the new children is their interned
        pair. This avoids another trip through reduction, including its
        dispatch and constructor machinery. No result from another
        region, a changed argument, or a suspended term can match.
        The large-stream fast path leaves fixed-budget traces intact.
        """
        if (not self.budget.adaptive or self.budget.declarations < 256
                or self.literal_pass is not None):
            return None
        head = self.nodes[self.heads[fn]]
        if (head[0] == "Rigid" and self.raw is not None
                and head[1] not in self.raw.quotients and head[1] != ("Nat", "succ")):
            rec = self.raw.recursors.get(head[1])
            if rec is not None:
                # For a single family, the major follows params, motive,
                # branches and indices. Only reuse *strictly* earlier
                # prefixes. Keep the ordinary multi-family dispatcher.
                if not isinstance(rec, tuple) or len(rec) != 2:
                    return None
                spec, ctors = rec
                if (head[1] in self.raw.mutual or self.lengths[fn] >=
                        spec["numParams"] + len(ctors) + 1 + spec["numIndices"]):
                    return None
        elif head[0] != "V":
            return None
        return self.ids.get(("App", fn, arg))

    def edit(self, term, cutoff, shift, replacement=None):
        return _drive(self._edit(term, cutoff, shift, replacement))

    def _select(self, fn, major):
        """After moving the major premise, find a nullary branch.

        The recursor and its full original application have already
        been type checked. A nullary constructor requires no additional
        arguments. Return the original branch before applying the same
        substitution to it.
        """
        head, obj = self.nodes[self.heads[fn]], self.nodes[major]
        if self.raw is None or head[0] != "Rigid" or obj[0] != "Rigid":
            return None
        rec = self.raw.recursors.get(head[1])
        if rec is None or head[1] in self.raw.mutual:
            return None
        spec, ctors = rec
        if (spec["numParams"] or spec["numIndices"] or not spec["hasLargeElim"]
                or self.lengths[fn] != len(ctors) + 1):
            return None
        owner = self.raw.constructors.get(obj[1])
        if (owner is None or owner[0] != self.raw.name(spec["name"])
                or self.raw.widths[obj[1]]):
            return None
        for _ in range(len(ctors) - 1 - owner[1]):
            self.budget.tick()
            fn = self.nodes[fn][1]
        return self.nodes[fn][2]

    def _edge(self, term, cutoff, shift, replacement):
        """An exact edit on a child need not create another traversal.

        This is only a direct hit in this arena. A miss, even if the
        canonicalized key would hit, goes through the original reduction.
        Each parent visit pays for at most two child probes. No key or
        answer is published here. In particular, do not create a cache
        entry until the underlying edit finishes.
        """
        if self.budget.adaptive and self.budget.declarations >= 256:
            return self.edits.get(_edit_key(term, cutoff, shift, replacement))
        return None

    def _edit(self, term, cutoff, shift, replacement=None):
        """Raise free indices, or remove a binder and substitute its argument.

        cutoff counts binders crossed so far. A replacement starts in the
        outer context and must be weakened by exactly this amount on insertion.
        Rebuilding an application may create a redex. Contract it immediately.
        """
        self.budget.tick()
        if self.need[term] <= cutoff:
            return term
        # Dropping an unused binder still shifts more distant free
        # variables. That shift is shared regardless of the supplied value.
        if replacement is not None and not ((self.support[term] >> cutoff) & 1):
            replacement = None
        # If no variable lies beyond this binder, replacing it by V n
        # just weakens all affected slots by n. With n=0 nothing changes.
        if (replacement is not None and self.need[term] == cutoff + 1
                and self.nodes[replacement][0] == "V"):
            shift = self.nodes[replacement][1]
            if not shift:
                return term
            replacement = None
        # For a pure renaming, moving the cutoff across unused slots
        # has no effect. The bit mask is an overapproximation, so we
        # only move it through proven zeros, never over a live binder.
        if replacement is None:
            mask = self.support[term]
            if cutoff and mask >= 0:
                lower = mask & ((1 << cutoff) - 1)
                cutoff = lower.bit_length()
            if cutoff == 0 and term in self.lifts:
                base, distance = self.lifts[term]
                if distance + shift >= 0:
                    term, shift = base, distance + shift
                    if not shift:
                        return term
        # With no free slot beyond the substituted variable, a shift
        # of the surviving outer variables is unobservable. All such
        # simultaneous edits can consult the ordinary substitution cache.
        if (replacement is not None and self.need[term] == cutoff + 1
                and self.budget.adaptive and self.budget.declarations >= 256):
            shift = -1
        key = _edit_key(term, cutoff, shift, replacement)
        if key in self.edits:
            return self.edits[key]
        kind, *args = self.nodes[term]
        if kind == "V":
            index = args[0]
            if replacement is not None and index == cutoff:
                answer = self.lift(replacement, cutoff)
            else:
                answer = self.make("V", index + shift)
        elif kind == "NatRun":
            value = yield self._edit(args[1], cutoff, shift, replacement)
            answer = self.numeral(args[0], value, args[2])
        elif kind in ("History", "Shift"):
            # Open histories occur only for a closed fold and an open
            # numeral tail. Re-evaluate after moving that tail.
            major = yield self._edit(args[1], cutoff, shift, replacement)
            answer = yield self._apply(args[0], major)
            if kind == "Shift":
                require(self.nodes[answer][0] == "History", "changed fold representation")
                answer = project(self, self.nodes[answer][3], 0, answer)
        elif kind == "Proj":
            value = yield self._edit(args[2], cutoff, shift, replacement)
            answer = project(self, args[0], args[1], value)
        elif kind == "App":
            fn, arg = args
            if self.need[arg] > cutoff:
                cached = self._edge(arg, cutoff, shift, replacement)
                arg = cached if cached is not None else (yield self._edit(
                    arg, cutoff, shift, replacement))
            selected = self._select(fn, arg) if replacement is not None else None
            if selected is not None:
                answer = yield self._edit(selected, cutoff, shift, replacement)
            else:
                if self.need[fn] > cutoff:
                    cached = self._edge(fn, cutoff, shift, replacement)
                    fn = cached if cached is not None else (yield self._edit(
                        fn, cutoff, shift, replacement))
                answer = self._known_app(fn, arg)
                if answer is None:
                    answer = yield self._apply(fn, arg)
        elif kind in ("Pi", "Lam"):
            domain, body = args
            if self.need[domain] > cutoff:
                cached = self._edge(domain, cutoff, shift, replacement)
                domain = cached if cached is not None else (yield self._edit(
                    domain, cutoff, shift, replacement))
            if self.need[body] > cutoff + 1:
                cached = self._edge(body, cutoff + 1, shift, replacement)
                body = cached if cached is not None else (yield self._edit(
                    body, cutoff + 1, shift, replacement))
            answer = self.make(kind, domain, body)
        else:
            raise Decline("inconsistent context width")
        self.edits[key] = answer
        if (replacement is None and cutoff == 0 and shift > 0 and len(self.lifts) < 32768
                and answer != term and self.need[answer] == self.need[term] + shift):
            self.lifts.setdefault(answer, (term, shift))
        return answer

    def lift(self, term, by):
        return self.edit(term, 0, by) if by else term

    def instantiate(self, body, arg):
        if (not self.need[body] and self.budget.adaptive
                and self.budget.declarations >= 256):
            return body
        return self.edit(body, 0, -1, arg)

    def instantiate_many(self, term, args):
        """Remove a contiguous telescope, oldest argument first."""
        if not args or self.need[term] == 0:
            return term
        if len(args) == 1:
            require(args[0] is not None or not (self.support[term] & 1),
                    "missed dependent argument")
            return self.instantiate(term, args[0])
        return _drive(self._many(term, 0, tuple(args)))

    def _many(self, term, depth, values):
        # When this subgraph refers to at most one eliminated binder,
        # recover an ordinary edit and its shared cache. A delegated edit
        # consumes a tick at entry, as does each nondelegated case below.
        if (self.need[term] > depth and self.support[term] >= 0
                and 1 < len(values) <= 16):
            width = len(values)
            used = self.support[term] >> depth
            live = used & ((1 << width) - 1)
            if not live:
                return (yield self._edit(term, depth, -width))
            if not live & (live - 1):
                offset = live.bit_length() - 1
                value = values[-1-offset]
                require(value is not None, "missed dependent argument")
                # No nearer index occurs. The original shift still applies
                # to surviving outer variables. A closed replacement does
                # not depend on how much weakening its insertion requires.
                if not offset or not self.need[value]:
                    return (yield self._edit(term, depth + offset, -width, value))
                if used == live and self.nodes[value][0] == "V":
                    # No other affected index: uniform translation suffices.
                    shift = self.nodes[value][1] - offset
                    if not shift:
                        self.budget.tick()
                        return term
                    return (yield self._edit(term, depth, shift))
        self.budget.tick()
        if self.need[term] <= depth:
            return term
        # Preserve the number and placement of binders while excluding
        # replacements for variables absent from this exact subterm.
        used = self.support[term] >> depth
        if used & ((1 << len(values)) - 1) != (1 << len(values)) - 1:
            values = tuple(x if (used >> (len(values)-1-i)) & 1 else None
                           for i, x in enumerate(values))
        # No surviving outer variable may refer past the shortened
        # telescope. Positions of the remaining slots and their insertion
        # depth stay unchanged, including any internal gaps.
        if (self.need[term] - depth < len(values)
                and self.budget.adaptive and self.budget.declarations >= 256):
            values = values[depth - self.need[term]:]
        key = term, depth, values
        if key in self.multi:
            return self.multi[key]
        kind, *args = self.nodes[term]
        if kind == "V":
            distance = args[0] - depth
            if distance < len(values):
                value = values[-1-distance]
                require(value is not None, "missed dependent argument")
                result = self.lift(value, depth)
            else:
                result = self.make("V", args[0] - len(values))
        elif kind in ("Lam", "Pi", "App"):
            left, right = args
            z = depth + (kind != "App")
            if self.need[right] > z:
                right = yield self._many(right, z, values)
            selected = self._select(left, right) if kind == "App" else None
            if selected is not None:
                result = yield self._many(selected, depth, values)
            else:
                if self.need[left] > depth:
                    left = yield self._many(left, depth, values)
                if kind == "App":
                    result = self._known_app(left, right)
                    if result is None:
                        result = yield self._apply(left, right)
                else:
                    result = self.make(kind, left, right)
        elif kind == "Proj":
            obj = yield self._many(args[2], depth, values)
            result = project(self, args[0], args[1], obj)
        elif kind == "NatRun":
            tail = yield self._many(args[1], depth, values)
            result = self.numeral(args[0], tail, args[2])
        elif kind in ("History", "Shift"):
            major = yield self._many(args[1], depth, values)
            result = yield self._apply(args[0], major)
            if kind == "Shift":
                require(self.nodes[result][0] == "History", "changed fold representation")
                result = project(self, self.nodes[result][3], 0, result)
        else:
            raise Decline("unsupported multiple substitution")
        if len(self.multi) < 32768:
            self.multi[key] = result
        return result

    def apply_many(self, fn, args):
        """Use simultaneous beta only on syntactically adjacent lambdas."""
        i = 0
        while i < len(args):
            body, j = fn, i
            while j < len(args) and self.nodes[body][0] == "Lam":
                body = self.nodes[body][2]
                j += 1
            if j - i >= 2:
                fn = self.instantiate_many(body, args[i:j])
                i = j
            else:
                fn = self.apply(fn, args[i])
                i += 1
        return fn

    def suspend(self, fn, arg):
        require(self.allow_suspension and self.need[fn] == self.need[arg] == 0,
                "open suspended application")
        try:
            term = self.make("Deferred", fn, arg)
        except Decline:
            self.budget.pending_application = True
            raise
        self.budget.delay(self.arena, term)
        return term

    def apply(self, fn, arg):
        return _drive(self._apply(fn, arg))

    def _consume_fold(self, call, fn, arg):
        # Only closed Nat.rec over a constructor numeral, currently
        # suspended by the recursor evaluator. Expose one successor at
        # a fully applied function. Keep the IH as the exact smaller
        # suspended call and leave the pending-application flag set.
        if (call[0] != "Deferred" or not self.budget.pending_application
                or self.need[fn] or self.need[arg] or self.raw is None):
            return None
        _, rec, major = call
        h = self.nodes[self.heads[rec]]
        if (h[:2] != ("Rigid", ("Nat", "rec")) or self.lengths[rec] != 3
                or self.nodes[major][0] != "NatRun" or self.need[rec] or self.need[major]):
            return None
        _, succ, zero, count = self.nodes[major]
        if (self.nodes[zero] != ("Rigid",("Nat", "zero"),())
                or self.nodes[succ] != ("Rigid",("Nat", "succ"),())):
            return None
        group = self.raw.recursors.get(h[1])
        if group is None or h[1] in self.raw.mutual:
            return None
        spec, ctors = group
        if (not spec["hasLargeElim"] or spec["numParams"] or spec["numIndices"]
                or self.raw.name(spec["name"]) != ("Nat",)
                or [c.name for c in ctors] != [("Nat","zero"), ("Nat","succ")]
                or self.raw.widths[ctors[0].name] != 0 or self.raw.widths[ctors[1].name] != 1
                or self.raw.recursive_fields[ctors[1].name] != (0,)
                or ctors[1].name in self.raw.function_fields):
            return None
        step = self.nodes[rec][2]
        width = self.lengths[fn] + 1
        if not 2 <= width <= 8:
            return None
        from folds import body
        result = body(self, step, width + 2)
        if result is None or self.nodes[result][0] == "Lam":
            return None
        vals = [arg]
        for _ in range(width-1):
            self.budget.tick()
            _, fn, x = self.nodes[fn]
            vals.append(x)
        if any(self.nodes[self.heads[v]][0] != "Rigid" or
               self.nodes[self.heads[v]][1] not in self.raw.constructors for v in vals):
            return None
        key = ("unroll", rec, major, *vals)
        if key in self.apps:
            self.budget.tick()
            return self.apps[key]
        pred = self.numeral(succ, zero, count - 1)
        ih = self.suspend(rec, pred) if count > 1 else self.nodes[self.nodes[rec][1]][2]
        value = yield self._many(result, 0, (pred, ih, *reversed(vals)))
        if len(self.apps) < 32768:
            self.apps[key] = value
        return value

    def _apply(self, fn, arg):
        node = self.nodes[fn]
        if (node[0] == "App" and self.allow_suspension
                and self.nodes[self.heads[fn]][0] == "Deferred"):
            done = yield self._consume_fold(self.nodes[self.heads[fn]], fn, arg)
            if done is not None:
                return done
        if self.literal_pass is not None:
            if node[0] == "SuspendedFn" and not self.need[arg]:
                from string_literals import force_callback
                return (yield force_callback(self.literal_pass, node, arg))
            if (node[0] == "Proj" or (self.nodes[arg][0] == "NatRun"
                    and self.lengths[fn] == 3)):
                from folds import lazy_projection
                result = yield lazy_projection(self, fn, arg)
                if result is not None:
                    return result
        if (node[0] == "Proj" and self.nodes[node[3]][0] == "Deferred"
                and self.allow_suspension and not self.need[arg]):
            from folds import fixed_projection
            value = fixed_projection(self, node, arg)
            if value is not None:
                return value
        if node[0] == "Shift":
            from folds import apply_shift
            return apply_shift(self, fn, arg)
        if node[0] == "Lam":
            if not self.allow_suspension or self.need[fn] or self.need[arg]:
                return (yield self._edit(node[2], 0, -1, arg))
            # A closed redex can reappear on the current reduction path
            # (e.g. through propositional casts). Keep that exact application
            # neutral. Do not guess its value or classify its arguments.
            key = fn, arg
            if key in self.active_beta:
                return self.suspend(fn, arg)
            self.active_beta.add(key)
            try:
                return (yield self._edit(node[2], 0, -1, arg))
            finally:
                self.active_beta.remove(key)
        if self.raw is not None and self.raw.recursors:
            if (node == ("Rigid", ("Nat", "succ"), ())
                    and self.raw.constructors.get(node[1]) == (("Nat",), 1)
                    and self.raw.constructors.get(("Nat", "zero")) == (("Nat",), 0)
                    and self.raw.widths[node[1]] == 1
                    and self.raw.recursive_fields[node[1]] == (0,)
                    and node[1] not in self.raw.function_fields
                    and self.raw.families[("Nat",)][0]["numParams"] == 0
                    and self.raw.families[("Nat",)][0]["numIndices"] == 0):
                return self.numeral(fn, arg, 1)
            if node[0] in ("App", "Rigid", "Proj"):
                head = self.nodes[self.heads[fn]]
                if head[0] in ("V", "Proj"):
                    return self.make("App", fn, arg)
                if head[0] == "Rigid" and head[1] not in self.raw.quotients:
                    rec = self.raw.recursors.get(head[1])
                    if rec is None:
                        return self.make("App", fn, arg)
                    spec, ctors = rec
                    # Only a major premise can trigger an iota step.
                    arity = spec["numParams"] + len(ctors) + 1 + spec["numIndices"]
                    if head[1] in self.raw.mutual:
                        arity = self.raw.mutual[head[1]][0]
                    if not spec["hasLargeElim"] or self.lengths[fn] != arity:
                        return self.make("App", fn, arg)
                    if (head[1] == ("Nat", "rec") and self.nodes[arg][0] == "Proj"
                            and self.nodes[self.nodes[arg][3]][0] == "Deferred"):
                        from residue import reduce_periodic
                        result = reduce_periodic(self, fn, arg)
                        if result is not None:
                            return result
                    if self.nodes[self.heads[arg]][0] == "Shift":
                        # An open predecessor chain may be exposed by
                        # substitution or one checked constructor equation.
                        from folds import stuck_countdown
                        if (self.allow_suspension and head[1] not in self.raw.mutual
                                and not spec["isK"] and not spec["hasEta"]
                                and stuck_countdown(self, arg)):
                            return self.make("App", fn, arg)
                        require(self.allow_suspension, "delayed recursive major")
                        self.budget.pending_application = True
                        return self.make("App", fn, arg)
                    # A local variable or a stuck projection is not a
                    # constructor. Substitution rebuilds this application
                    # if the major changes. Keep K and eta paths intact.
                    if (head[1] not in self.raw.mutual and not spec["isK"] and not spec["hasEta"]
                            and self.nodes[self.heads[arg]][0] in ("V", "Proj")):
                        return self.make("App", fn, arg)
            key = (fn, arg)
            if key in self.apps:
                self.budget.tick()
                return self.apps[key]
            value = yield reduce_app(self, fn, arg)
            if value is not None:
                # Normal forms are interned under a fixed signature for this
                # region. Publish a result only after its reduction finishes.
                if len(self.apps) < 32768:
                    self.apps[key] = value
                return value
        return self.make("App", fn, arg)

    def numeral(self, successor, base, count):
        """Keep a successor count and a possibly open residual term."""
        if not count:
            return base
        tail = self.nodes[base]
        if tail[:2] == ("NatRun", successor):
            base, count = tail[2], count + tail[3]
        require(0 < count and count.bit_length() <= 1024, "successor count limit")
        return self.make("NatRun", successor, base, count)

    def copies(self, ctor, tail, count):
        """Represent C^count(tail) for one verified closed endomorphism."""
        if not count:
            return tail
        require(not self.need[ctor] and not self.need[tail], "open constructor run")
        item = self.nodes[tail]
        if item[:2] == ("CtorRun", ctor):
            count += item[3]
            tail = item[2]
        require(0 < count <= 262_144, "constructor run length")
        return self.make("CtorRun", ctor, tail, count)

    def unapp(self, term):
        node = self.nodes[term]
        if node[0] == "NatRun":
            _, fn, base, n = node
            return fn, self.numeral(fn, base, n - 1)
        if node[0] == "CtorRun":
            return node[1], self.copies(node[1], node[2], node[3] - 1)
        return node[1], node[2]

    def sort(self, term):
        node = self.nodes[term]
        if node[0] != "Sort":
            raise Reject("expected a type")
        return node[1]

    def _bind(self, ctx, domain):
        require(len(ctx) < 96, "conversion binder depth")
        return ctx + ((domain, None),)

    def _spine(self, term, *, projections=False):
        """Split a normal neutral at its variable or opaque head."""
        args = []
        while self.nodes[term][0] in ("App", "NatRun", "CtorRun"):
            self.budget.tick()
            term, arg = self.unapp(term)
            args.append(arg)
        require(self.nodes[term][0] in ("V", "Rigid")
                or (projections and self.nodes[term][0] == "Proj"), "unsupported neutral head")
        args.reverse()
        return term, args

    def _head_type(self, head, ctx):
        self.budget.tick()
        node = self.nodes[head]
        if node[0] == "V":
            i = node[1]
            require(0 <= i < len(ctx), "missing conversion context")
            domain, value = ctx[-1 - i]
            require(value is None, "unsubstituted local definition")
            return self.lift(domain, i + 1)
        if node[0] == "Proj":
            _, family, slot, origin = node
            root, args = self._spine(origin, projections=True)
            ty = self._head_type(root, ctx)
            for arg in args:
                _, body = self._function(ty)
                ty = self.instantiate(body, arg)
            return field_type(self, family, slot, origin, ty)
        if (head not in self.rigid_types and node[0] == "Rigid"
                and self.allow_suspension and getattr(self, "constant", None)):
            # A replayed theorem is still checked through its declaration.
            # Never infer a missing type from the use site.
            self.constant(node[1], node[2])
        require(head in self.rigid_types, "missing rigid annotation")
        return self.rigid_types[head]

    def _function(self, ty):
        node = self.nodes[ty]
        require(node[0] == "Pi", "unresolved neutral function type")
        return node[1], node[2]

    def _proposition(self, ty, ctx):
        """Whether the *type* ty lives in Sort 0. Prop itself lives in Sort 1."""
        self.budget.tick()
        node = self.nodes[ty]
        if node[0] == "Sort":
            return False
        if node[0] == "Pi":
            # imax u v is zero exactly when the codomain's universe v is zero.
            return self._proposition(node[2], self._bind(ctx, node[1]))
        head, args = self._spine(ty)
        classifier = self._head_type(head, ctx)
        for arg in args:
            _, body = self._function(classifier)
            classifier = self.instantiate(body, arg)
        result = self.nodes[classifier]
        require(result[0] == "Sort", "unresolved sort of neutral type")
        return result[1].zero

    def _separate_projections(self, left, right, ty, xs, ys, ctx):
        """A negative certificate for distinct applied data projections.

        Only compare the same local argument to exact endomorphisms on
        a closed data family. Each projection must be stuck on a checked
        case split whose major cannot reduce in this context. Apartness
        of the projection heads then persists through application.
        """
        if (self.raw is None or not self.allow_suspension or self.budget.pending_k
                or self.budget.pending_application or self.budget.abstracted
                or len(xs) != 1 or xs != ys or self.nodes[xs[0]][0] != "V"):
            return False
        l, r = self.nodes[left], self.nodes[right]
        if l[0] != "Proj" or r[0] != "Proj" or l[1] == r[1]:
            return False
        field = self.nodes[ty]
        if field[0] != "Pi" or field[1] != field[2] or self.need[ty]:
            return False
        data = self.nodes[field[1]]
        family = self.raw.families.get(data[1]) if data[0] == "Rigid" else None
        if family is None or len(family[1]) < 2 or not family[0]["hasLargeElim"]:
            return False

        from folds import explicit_countdown, stuck_countdown
        for projection in (l, r):
            origin = projection[3]
            head = self.heads[origin]
            h = self.nodes[head]
            if (h[0] != "Rigid" or h[1] not in self.raw.recursors
                    or h[1] in self.raw.mutual):
                return False
            spec, ctors = self.raw.recursors[h[1]]
            if (not spec["hasLargeElim"] or len(ctors) < 2 or spec["isK"]
                    or spec["hasEta"] or spec["numIndices"] or spec["numParams"]):
                return False
            _, args = self._spine(origin)
            pos = 1 + len(ctors)
            if len(args) <= pos:
                return False
            major = args[pos]
            if (self.nodes[major][0] != "V" and not stuck_countdown(self, major)
                    and not explicit_countdown(self, major)):
                return False
            actual = self._head_type(head, ctx)
            for arg in args:
                actual = self.instantiate(self._function(actual)[1], arg)
            if self._proposition(actual, ctx):
                return False
        return (ty == self._head_type(right, ctx) and not self.budget.pending_k
                and not self.budget.pending_application and not self.budget.abstracted)

    def _neutral(self, left, right, ctx):
        """Compare checked neutrals in a position where proofs cannot be erased.

        Earlier equal arguments justify using the left substitution to give
        the next pair a common type, even if the family is dependent.
        """
        lhs, rhs = self.nodes[left], self.nodes[right]
        if lhs[0] == rhs[0] == "CtorRun" and lhs[1] == rhs[1]:
            domain, _ = self._function(self._head_type(lhs[1], ctx))
            shared = min(lhs[3], rhs[3])
            a = self.copies(lhs[1], lhs[2], lhs[3] - shared)
            b = self.copies(rhs[1], rhs[2], rhs[3] - shared)
            self._equal_at(a, b, domain, ctx)
            return
        if lhs[0] == rhs[0] == "NatRun" and lhs[1] == rhs[1]:
            # Cancel only matching successor constructors. A remaining
            # open term must still pass ordinary typed conversion.
            domain, _ = self._function(self._head_type(lhs[1], ctx))
            common = min(lhs[3], rhs[3])
            x = self.numeral(lhs[1], lhs[2], lhs[3] - common)
            y = self.numeral(rhs[1], rhs[2], rhs[3] - common)
            self._equal_at(x, y, domain, ctx)
            return
        # An applied projection is neutral when its origin is stuck.
        # For identical heads reconstruct the field's full dependent
        # function type before comparing any arguments.
        lh, xs = self._spine(left, projections=True)
        rh, ys = self._spine(right, projections=True)
        ty = self._head_type(lh, ctx)
        if lh != rh:
            l, r = self.nodes[lh], self.nodes[rh]
            if l[0] == "Proj" or r[0] == "Proj":
                if l[:3] != r[:3]:
                    try:
                        apart = self._separate_projections(lh, rh, ty, xs, ys, ctx)
                    except Reject as exc:
                        raise Decline("unresolved projection types") from exc
                    if apart:
                        raise Reject("distinct blocked projection functions")
                require(l[:3] == r[:3], "distinct projection heads")
                try:
                    self._neutral(l[3], r[3], ctx)
                except Reject as exc:
                    raise Decline("undecided projected origins") from exc
            else:
                self._head_type(rh, ctx)
                raise Reject("different neutral heads")
        require(len(xs) == len(ys), "inconsistent neutral arity")
        for i, (x, y) in enumerate(zip(xs, ys, strict=True)):
            domain, body = self._function(ty)
            self._equal_at(x, y, domain, ctx)
            if i + 1 < len(xs):
                ty = self.instantiate(body, x)

    def _projection_pair(self, left, right, ctx):
        """Compare stuck data projections with neutral origins.

        This is called only after proof, function and record eta checks on
        the field type. Congruence on matching neutral applications is
        sufficient. A failed comparison of the *whole* records does not
        prove a mismatch of their projections.
        """
        x, y = self.nodes[left], self.nodes[right]
        if x[0] != "Proj" and y[0] != "Proj":
            return False
        if x[0] != "Proj":
            x, y = y, x
            left, right = right, left
        if y[0] not in ("V", "Proj"):
            return False
        if y[0] == "Proj" and x[1:3] != y[1:3]:
            return False
        a = x[3]
        b = y[3] if y[0] == "Proj" else None

        # Only positive congruence for a common opaque or stuck head.
        # Both projections were already typechecked at this same field.
        # Typed argument conversion can erase proof parameters. Failing
        # to match whole records never proves their projections differ.
        if (b is not None and self.heads[a] == self.heads[b]
                and self.nodes[self.heads[a]][0] == "Rigid"):
            try:
                self._neutral(a, b, ctx)
            except Reject as exc:
                raise Decline("unresolved rigid projection arguments") from exc
            return True

        def inspect_local(term):
            head, args = self._spine(term)
            require(self.nodes[head][0] == "V", "nonlocal projection origin")
            ty = self._head_type(head, ctx)
            for arg in args:
                _, body = self._function(ty)
                ty = self.instantiate(body, arg)
            require(not self._proposition(ty, ctx), "proof projection origin")
            return head

        l = inspect_local(a)
        if b is None:
            self._head_type(right, ctx)
            raise Reject("projection differs from local variable")
        r = inspect_local(b)
        if l != r:
            raise Reject("distinct local projection origins")
        try:
            self._neutral(a, b, ctx)
        except Reject as exc:
            raise Decline("unresolved projection arguments") from exc
        return True

    def _equal_at(self, left, right, ty, ctx):
        """Compare two already typed terms at their common type ty."""
        self.budget.tick()
        if left == right:
            return
        if self._proposition(ty, ctx):
            self.proof_step = True
            return
        kind = self.nodes[ty][0]
        if kind == "Sort":
            self.equal_types(left, right, ctx)
        elif kind == "Pi":
            # Function eta. Weaken each function before applying it to the
            # same fresh variable. The codomain already binds this variable.
            domain, body = self._function(ty)
            extended = self._bind(ctx, domain)
            arg = self.make("V", 0)
            x = self.apply(self.lift(left, 1), arg)
            y = self.apply(self.lift(right, 1), arg)
            if (x != y and self.raw is not None and self.allow_suspension
                    and self.budget.pending_k and not self.budget.pending_application
                    and not self.budget.abstracted):
                from reductions import eta_k_minor
                x = eta_k_minor(self, x, arg, extended)
                y = eta_k_minor(self, y, arg, extended)
            self._equal_at(x, y, body, extended)
        else:
            if self.raw is not None and self.raw.recursors:
                from folds import expand_projection
                if (expand_projection(self, left, right) == right
                        or expand_projection(self, right, left) == left):
                    return
            if self.raw is not None and compare_fields(self, left, right, ty, ctx):
                return
            if self.raw is not None and self._projection_pair(left, right, ctx):
                return
            self._neutral(left, right, ctx)

    def equal_types(self, left, right, ctx=()):
        """Compare already checked types. The context uses Pass.infer's format."""
        self.budget.tick()
        if left == right:
            return
        require(max(self.need[left], self.need[right]) <= len(ctx), "missing conversion context")
        x, y = self.nodes[left], self.nodes[right]
        if x[0] == y[0] == "Pi":
            self.equal_types(x[1], y[1], ctx)
            self.equal_types(x[2], y[2], self._bind(ctx, x[1]))
        elif x[0] == y[0] == "Sort":
            raise Reject("different universe levels")
        elif x[0] in ("Sort", "Pi") or y[0] in ("Sort", "Pi"):
            raise Reject(f"incompatible type heads {x[0]} and {y[0]}")
        else:
            self._neutral(left, right, ctx)


class _DifferentPayloads(Exception):
    """Both data indices were reconstructed through checked constructors."""


class _PositiveIndex(Exception):
    """A closed natural index is positive but the proof has zero."""


class _DifferentIndices(Exception):
    """Two verified data indices of the same checked equality differ."""


class _ContextLimit(Decline):
    """Only a typing-context overflow may retry uniform function lets."""


class Pass:
    """An interned term arena for one compatible universe environment."""
    # Only private, noncached family passes can claim a larger telescope.
    context_limit = 96

    def __init__(self, raw, known, budget, zero):
        self.raw = raw
        self.known = known
        self.budget = budget
        self.nf = Normal(budget)
        self.nf.raw = raw
        # All reduction calls run under this live pass. A bound method
        # would keep its entire region, declaration graph and reader alive
        # until the cyclic collector revisits a potentially old generation.
        owner = proxy(self)
        self.nf.constant = lambda name, us: owner.constant(name, us)
        self.byte_encoding = None
        self.zero = zero
        self.levels = {}
        self.typed = {}
        self.scopes = {}
        self.numerals = []
        self.constants = {}
        self.inferred_types = {}
        self.replayed = {}
        self.retry_lets = False
        self.prove_apart = False
        self.expand_strings = False
        self.verified_strings = None
        self.keep_maps = self.saw_map = self.keep_data = False

    def literal(self, number):
        """Lower small numerals to checked constructors. No arithmetic by name."""
        nat, z, s = ("Nat",), ("Nat", "zero"), ("Nat", "succ")
        if not self.numerals:
            family = self.raw.families.get(nat)
            if family is None:
                raise Reject("natural literal requires the Nat inductive")
            spec, ctors = family
            if (spec["numParams"] or spec["numIndices"] or self.known[nat].params
                    or [c.name for c in ctors] != [z, s]):
                raise Reject("invalid Nat family for literals")
            ty, kind = self.constant(nat, ())
            zero, zero_type = self.constant(z, ())
            successor, succ_type = self.constant(s, ())
            if (self.nf.nodes[kind] != ("Sort", self.zero.succ()) or zero_type != ty
                    or self.nf.nodes[succ_type] != ("Pi", ty, ty)):
                raise Reject("invalid natural constructor types")
            self.numerals.append(zero)
            self.nat_type = ty
            self.successor = successor
        return self.nf.numeral(self.successor, self.numerals[0], number), self.nat_type

    def level(self, index, env):
        self.budget.tick()
        key = index, env
        if key in self.levels:
            return self.levels[key]
        kind, *args = self.raw.levels[index]
        if kind == "zero":
            value = self.zero
        elif kind == "param":
            value = dict(env).get(args[0])
            if value is None:
                raise Reject("unbound universe parameter")
        elif kind == "succ":
            value = self.level(args[0], env).succ()
        else:
            x = self.level(args[0], env)
            y = self.level(args[1], env)
            value = x.imax(y) if kind == "imax" else x.join(y)
        self.levels[key] = value
        return value

    def _replay(self, expr, env):
        """Normalize syntax of a previously checked closed declaration.

        Under a binder, use the raw de Bruijn variable. A let is evaluated
        as a lambda applied to its value. The resulting graph is independent
        of the caller's local variables. Keep this cache separate from typed
        results so replay can never certify an unchecked expression.
        """
        self.budget.tick()
        nf = self.nf
        key = expr, env
        if key in self.replayed:
            return self.replayed[key]
        # An earlier typed derivation can serve as normalization evidence,
        # never the converse. For established streams reuse the checked
        # closed value under this exact universe substitution. The typed
        # entry cannot escape a guard rollback or live across arenas.
        if not self.raw.widths_expr[expr]:
            prior = self.typed.get((expr, env, ()))
            if prior is not None and (nf.nodes[prior[0]][0] == "CtorRun"
                    or (self.budget.adaptive and self.budget.declarations >= 256
                        and nf.allow_suspension and not nf.need[prior[0]])):
                return prior[0]
        match self.raw.exprs[expr]:
            case ("bvar", i):
                value = nf.make("V", i)
            case ("sort", i):
                value = nf.make("Sort", self.level(i, env))
            case ("natVal", n):
                require(len(n) <= 256, "natural decimal budget")
                value, _ = self.literal(int(n))
            case ("byteArrayVal", digits):
                from byte_literals import literal
                value, _ = literal(self, digits)
            case ("strVal", text):
                from string_literals import literal
                value, _ = literal(self, text)
            case ("const", name, indices):
                levels = tuple(self.level(i, env) for i in indices)
                decl = self.known.get(name)
                # Theorems are opaque. Replaying earlier checked syntax
                # only needs this rigid head at the exact levels. Defer
                # normalizing the statement until a typed use demands it.
                # Neither the typed nor the constant cache is populated.
                if (self.budget.adaptive and self.budget.declarations >= 256
                        and nf.allow_suspension and decl is not None
                        and decl.tag == "thm" and len(levels) == len(decl.params)
                        and (name, levels) not in self.constants):
                    value = nf.make("Rigid", name, levels)
                elif (self.budget.adaptive and self.budget.declarations >= 256
                      and nf.allow_suspension and decl is not None
                      and decl.tag == "def" and len(levels) == len(decl.params)
                      and (name, levels) not in self.constants
                      and name not in self.raw.replay_identities
                      and not (self.keep_maps or self.keep_data or self.expand_strings)):
                    # A previous declaration has already checked this type
                    # and body. A replay in a value position only needs the
                    # body, under precisely this universe substitution.
                    # No typed result or constant entry is published.
                    scope = tuple(zip(decl.params, levels))
                    value = yield self._replay(decl.value, scope)
                else:
                    value, _ = self.constant(name, levels)
            case ("proj", name, i, src):
                value = project(nf, name, i, (yield self._replay(src, env)))
            case ("app", f, x):
                args = [x]
                while (len(args) < 12 and self.raw.exprs[f][0] == "app"
                       and (f, env) not in self.replayed):
                    self.budget.tick()
                    _, f, x = self.raw.exprs[f]
                    args.append(x)
                fn = yield self._replay(f, env)
                if (len(args) == 1 and self.raw.widths_expr[expr] == 0
                        and self.raw.exprs[args[0]][:2] == ("app", f)
                        and fn in nf.rigid_types
                        and nf.nodes[nf.rigid_types[fn]][0] == "Pi"
                        and self._unary_constructor(f, fn, nf.nodes[nf.rigid_types[fn]])):
                    count, leaf = self._chain(f, args[0])
                    value = nf.copies(fn, (yield self._replay(leaf, env)), count)
                else:
                    body, width = fn, 0
                    while width < len(args) and nf.nodes[body][0] == "Lam":
                        body = nf.nodes[body][2]
                        width += 1
                    actual = []
                    for i,x in enumerate(reversed(args)):
                        # Only replayed, already-checked arguments may be
                        # skipped. The exact same adjacent lambda group will
                        # be eliminated by apply_many, in reverse slot order.
                        if width >= 2 and i < width and not (nf.support[body] & (1 << (width-1-i))):
                            actual.append(None)
                            continue
                        delayed = (self._callback(x) if x != args[0]
                                   and self.raw.widths_expr[args[0]] else None)
                        if delayed is not None:
                            actual.append(delayed[0])
                        else:
                            actual.append((yield self._replay(x, env)))
                    value = nf.apply_many(fn, actual)
            case ("forallE" | "lam" as binder, d, body):
                domain = yield self._replay(d, env)
                out = yield self._replay(body, env)
                value = nf.make("Pi" if binder == "forallE" else "Lam", domain, out)
            case ("letE", _, rhs, body):
                if self._deep_lets(expr):
                    value, _ = yield self._closed_lets(expr, env)
                    if len(self.replayed) < 32768:
                        self.replayed[key] = value
                    return value
                x = yield self._replay(rhs, env)
                out = yield self._replay(body, env)
                value = nf.instantiate(out, x)
            case _:
                raise Decline("unsupported replay expression")
        if len(self.replayed) < 32768:
            self.replayed[key] = value
        return value

    def _expensive_function(self, decl, ty):
        """Bound the lookahead for open computations with a large numeral."""
        nf = self.nf
        form = self.raw.exprs[decl.value]
        shape = nf.nodes[ty]
        if (shape[0] != "Pi" or nf.need[shape[2]]
                or not self.raw.widths_expr[form[2]]):
            return False
        domain = nf.nodes[nf.heads[shape[1]]]
        if (domain[0] != "Rigid" or domain[1] not in self.raw.families
                or self.raw.families[domain[1]][0]["isImpredicative"]):
            return False
        result = nf.nodes[nf.heads[shape[2]]]
        if result[0] != "Rigid" or result[1] not in self.raw.families:
            return False
        spec = self.raw.families[result[1]][0]
        if spec["isImpredicative"] or spec["hasEta"]:
            return False
        # Look for a potential unary traversal beyond the ordinary
        # structural descent range. This affects scheduling only. A
        # numeral is never taken as evidence for an operation's result.
        seen, todo = set(), [self.raw.exprs[form[2]][3]]
        while todo and len(seen) < 512:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            self.budget.tick()
            node = self.raw.exprs[i]
            if node[0] == "natVal":
                if len(node[1]) > 4 or int(node[1]) > 8192:
                    return True
            elif node[0] in ("letE", "app", "lam", "forallE"):
                todo.extend(node[1:])
            elif node[0] == "proj":
                todo.append(node[3])
        return False

    def _callback(self, expr):
        """Represent one closed callback by its checked declaration.

        Only an argument supplied alongside an open input may use this
        representation. The constant and its data type are both closed,
        monomorphic and already checked. No new declaration can occur in
        this older function. Do not put the marker in the constant cache
        or use it to infer the type of any function application.
        """
        atom = self.raw.exprs[expr]
        if atom[0] != "const" or atom[2]:
            return None
        name = atom[1]
        decl = self.known.get(name)
        if decl is None or decl.params or decl.tag != "def":
            return None
        form = self.raw.exprs[decl.value]
        if form[0] != "lam" or self.raw.exprs[form[2]][0] != "letE":
            return None
        if self.nf.allow_suspension:
            annotation = _drive(self._replay(decl.annotation, ()))
        else:
            annotation, _ = self.infer(decl.annotation, ())
        if not self._expensive_function(decl, annotation):
            return None
        if self.nf.allow_suspension:
            self.budget.pending_application = True
        else:
            self.budget.abstracted = True
        return self.nf.make("SuspendedFn", name, ()), annotation

    def _map_type(self, ty):
        """Detect a closed higher-kinded transformation for scheduling only.

        For F : Sort u -> Sort v the signature ends in T a -> F a.
        This does not assume a law or even inspect the implementation.
        """
        nodes = self.nf.nodes
        shape = nodes[ty]
        if shape[0] != "Pi":
            return False
        first = nodes[shape[1]]
        if (first[0] != "Pi" or nodes[first[1]][0] != "Sort"
                or nodes[first[2]][0] != "Sort"):
            return False
        count = 0
        while count < 12 and shape[0] == "Pi":
            self.budget.tick()
            domain = nodes[shape[1]]
            shape = nodes[shape[2]]
            count += 1
        return (count >= 3 and domain[0] == shape[0] == "App"
                and nodes[domain[1]][0] == "Rigid" and nodes[domain[2]] == ("V", 0)
                and nodes[shape[1]] == ("V", count - 1) and nodes[shape[2]] == ("V", 1))

    def _data_or_iterator(self, decl):
        """Heuristic only, after exhausting a transparent pass.

        A closed data builder often supplies a large payload to a
        conditional. A higher order function whose second argument is
        a callback indexed by its first often represents an iterator.
        Both can be compared by congruence without running them.
        """
        forms = self.raw.exprs
        ty = forms[decl.annotation]
        if ty[0] == "app":
            return forms[decl.value][0] == "app"
        if ty[0] != "forallE":
            return False
        body = forms[ty[2]]
        return (body[0] == "forallE" and forms[body[1]][0] == "forallE"
                and self.raw.widths_expr[body[1]] == 1)

    def constant(self, name, us):
        """Only previous declarations can be instantiated."""
        decl = self.known.get(name)
        if decl is None:
            raise Reject("undeclared constant")
        if len(us) != len(decl.params):
            raise Reject("wrong universe arity")
        key = name, us
        if key in self.constants:
            self.budget.tick()
            return self.constants[key]
        scope = tuple(zip(decl.params, us))
        if self.nf.allow_suspension:
            annotation = _drive(self._replay(decl.annotation, scope))
        else:
            annotation, _ = self.infer(decl.annotation, scope)
        # In a private ground theorem pass, retain certain earlier
        # definitions as named neutral terms at their full checked type.
        # Congruence remains valid after unfolding. This is never an
        # equation about a function's body, nor an inference of injectivity.
        withhold = (decl.tag == "def" and not us and (
            (self.keep_maps and self._map_type(annotation))
            or (self.keep_data and self._data_or_iterator(decl))))
        if decl.tag == "def" and not withhold:
            if (self.nf.allow_suspension
                    and self.raw.replay_identities.get(name) == len(us)):
                # Exact Pi (Sort u) (Sort u) signature, instantiated at the
                # requested levels above. Only the bound variable survives.
                domain = self.nf.nodes[annotation][1]
                value = self.nf.make("Lam", domain, self.nf.make("V", 0))
            elif self.nf.allow_suspension:
                value = _drive(self._replay(decl.value, scope))
            else:
                value, _ = self.infer(decl.value, scope)
        else:
            value = self.nf.make("Rigid", name, us)
            self.nf.rigid_types[value] = annotation
        self.constants[key] = value, annotation
        return value, annotation

    def _chain(self, fn, leaf):
        count = 1
        while (form := self.raw.exprs[leaf])[:2] == ("app", fn):
            self.budget.tick()
            leaf = form[2]
            count += 1
        return count, leaf

    def _unary_constructor(self, fn, f, pi):
        # The head must be the constructor itself, never a definition,
        # variable, partial application, quotient eliminator or recursor.
        nf, raw = self.nf, self.raw
        if pi[1] != pi[2] or nf.need[pi[1]]:
            return False
        source = raw.exprs[fn]
        if source[0] != "const" or source[2] or nf.nodes[f] != ("Rigid", source[1], ()):
            return False
        ctor = source[1]
        if ctor not in raw.constructors or ctor == ("Nat", "succ"):
            return False
        family, _ = raw.constructors[ctor]
        if family not in raw.families or family in raw.mutual:
            return False
        spec = raw.families[family][0]
        return (not spec["numParams"] and not spec["numIndices"]
                and nf.nodes[pi[1]] == ("Rigid", family, ())
                and raw.widths[ctor] == 1 and raw.recursive_fields[ctor] == (0,)
                and ctor not in raw.function_fields and ctor not in raw.recursors
                and ctor not in raw.quotients)

    def infer(self, expr, env, ctx=()):
        return _drive(self._infer(expr, env, ctx))

    def _read_mask(self, expr):
        """Free variables of immutable input syntax. -1 is conservative."""
        width = self.raw.widths_expr[expr]
        if width <= 1:
            return width
        if width > 48:
            return -1
        if expr in self.scopes:
            return self.scopes[expr]
        if len(self.scopes) >= 32768:
            return -1
        self.budget.tick()
        f = self.raw.exprs[expr]
        if f[0] == "bvar":
            mask = 1 << f[1]
        elif f[0] == "app":
            mask = (yield self._read_mask(f[1])) | (yield self._read_mask(f[2]))
        elif f[0] == "proj":
            mask = yield self._read_mask(f[3])
        elif f[0] in ("lam", "forallE", "letE"):
            mask = (yield self._read_mask(f[1])) | ((yield self._read_mask(f[-1])) >> 1)
            if f[0] == "letE":
                mask |= yield self._read_mask(f[2])
        else:
            return -1
        if len(self.scopes) < 32768:
            self.scopes[expr] = mask
        return mask

    def _scope(self, expr, ctx):
        """Key by the exact referenced telescope, never renumbering locals.

        A slot was created in the context *before* its own binder. Follow
        both its type and its assignment to older slots. A missing or wide
        mask keeps the complete key. Only the key changes: derivations and
        all conversions still see the full original context. The leading
        integer cannot collide with an ordinary (domain, value) pair.
        """
        if not ctx:
            return ()
        width = self.raw.widths_expr[expr]
        if not width:
            return ()
        if not isinstance(ctx, tuple) or width > min(32, len(ctx)):
            return ctx
        if getattr(self, "_deep_scope",False):
            return ctx
        mask = 1 if width == 1 else self.scopes.get(expr)
        if mask is None:
            try:
                mask = _drive(self._read_mask(expr))
            except _Depth:
                # Context pruning is optional; retain the entire telescope.
                self._deep_scope = True
                return ctx
        positions, slots = 0, []
        while mask:
            if mask < 0 or mask.bit_length() > min(32, len(ctx)):
                return ctx
            bit = mask & -mask
            index = bit.bit_length() - 1
            slot = ctx[-index-1]
            slots.append(slot)
            positions |= bit
            domain, value = slot
            prior = self.nf.support[domain]
            if value is not None:
                prior |= self.nf.support[value]
            mask = (mask ^ bit) | (prior << (index + 1))
        return positions, *slots

    def _checked_default(self, fn, args):
        if len(args) != 2 or self.nf.allow_suspension:
            return False
        head, arg = self.raw.exprs[fn], self.raw.exprs[args[0]]
        if head[0] != "const" or arg[0] != "const" or arg[2]:
            return False
        default = getattr(self.raw, "closed_defaults", {}).get(head[1])
        if default is None:
            return False
        decl = self.known.get(arg[1])
        return (decl is not None and decl.tag == "def" and not decl.params
                and decl.annotation == default)

    def _long_binary(self, fn, lhs):
        # A depth overflow while computing optional cache keys can affect
        # later, unrelated terms. Do not apply the fixed-point criterion
        # to short binary applications that can use ordinary inference.
        forms = self.raw.exprs
        for _ in range(16):
            self.budget.tick()
            row = forms[lhs]
            if row[0] != "app":
                return False
            self.budget.tick()
            left = forms[row[1]]
            if left[:2] != ("app", fn):
                return False
            lhs = left[2]
        return True

    def _fold_fixed(self, fn, op, fty, args, env, ctx):
        """Prove a long left fold constant by a checked induction step.

        The operator must have closed A -> B -> A type. Check the seed
        and one right operand generalized over a fresh oldest Nat binder,
        then check op seed operand reduces to seed. Match *every* actual
        operand as an instance, preserving the exact surrounding context.
        No mismatch in this sufficient test is a rejection.
        """
        from copy import copy
        raw, nf = self.raw, self.nf
        forms = raw.exprs
        pi = nf.nodes[fty]
        require(not nf.need[fty] and pi[0]=="Pi", "dependent fold operator")
        inner = nf.nodes[pi[2]]
        require(inner[0]=="Pi" and not nf.need[inner[1]] and inner[2]==pi[1],
                "dependent fold result")
        lhs, rhs = args[1], args[0]
        rights = [rhs]
        while True:
            item = forms[lhs]
            if item[0]!="app" or forms[item[1]][:2]!=("app",fn):
                break
            self.budget.tick()
            self.budget.tick()
            rights.append(item[2])
            lhs = forms[item[1]][2]
        seed, seed_type = yield self._infer(lhs, env, ctx)
        require(seed_type == pi[1] and not nf.need[seed], "open fold seed")
        # Shape anti-unification retains unchanged subgraphs by exact raw
        # id. Only application nodes and a single shared numeral can vary.
        require(len(rights)>=2 and isinstance(ctx,tuple) and len(ctx)<64,
                "fold context")
        template = {}
        literals = set()
        def diff(a,b,depth):
            if a==b:
                return
            self.budget.tick()
            require(depth<32 and len(template)<64, "fold template budget")
            x,y = forms[a],forms[b]
            if x[0]==y[0]=="natVal":
                literals.add((a,b))
                template[a] = None
                return
            require(x[0]==y[0]=="app", "different fold operands")
            diff(x[1],y[1],depth+1)
            diff(x[2],y[2],depth+1)
            template[a] = x[1:]
        diff(rhs,rights[1],0)
        require(len(literals)==1, "fold parameter")
        slot, _ = next(iter(literals))
        # Check each template instance. The common nodes have already
        # passed the same wire checks and must remain identical. Literal
        # nodes are canonical nonnegative decimals checked at ingestion.
        for actual in rights:
            todo = [(rhs,actual)]
            aliases = {}
            while todo:
                key,idx = todo.pop()
                if key not in template:
                    require(key==idx,"changed fold constant")
                elif key in aliases:
                    # A separately decoded literal may have another raw id.
                    # Only the single already checked numeral parameter can
                    # alias by its canonical tag and spelling, never an app.
                    require(aliases[key] == idx or
                            (key == slot and forms[aliases[key]] == forms[idx]),
                            "inconsistent fold variable")
                else:
                    self.budget.tick()
                    aliases[key]=idx
                    node=forms[idx]
                    if key==slot:
                        require(node[0]=="natVal" and len(node[1])<=256,
                                "fold numeral")
                    else:
                        require(node[0]=="app","fold spine")
                        a,b=template[key]
                        todo.append((a,node[1]))
                        todo.append((b,node[2]))
        # Private indices cannot enter the source graph or its typing
        # caches. Prepending an oldest binder leaves all existing de
        # Bruijn references unchanged; forbid any free outer dependency.
        require(raw.widths_expr[rhs]<=len(ctx),"open fold operand")
        class Added:
            def __init__(self, base):
                self.base=base
                self.tail=[]
            def __getitem__(self,i):
                return self.base[i] if i<len(self.base) else self.tail[i-len(self.base)]
            def __len__(self):
                return len(self.base)+len(self.tail)
        new=copy(raw)
        new.exprs=Added(forms)
        new.widths_expr=Added(raw.widths_expr)
        table={}
        for key in sorted(template):
            # Wire references point to strictly earlier nodes. Rebuild in
            # index order, including a shared child discovered on a later edge.
            edges=template[key]
            table[key]=len(new.exprs)
            row=(("bvar",len(ctx)) if edges is None else
                 ("app",table.get(edges[0],edges[0]),table.get(edges[1],edges[1])))
            new.exprs.tail.append(row)
            new.widths_expr.tail.append(new.context_width(row))
        _,nat=self.literal(0)
        private=copy(self)
        private.raw=new
        private.scopes,private.typed,private.inferred_types,private.replayed={},{},{},{}
        try:
            item, ty=private.infer(table[rhs],env,((nat,None),)+ctx)
            require(ty==inner[1] and not nf.need[item],"dependent fold value")
            require(nf.apply_many(op,(seed,item))==seed,"not a fold fixed point")
        except Reject as err:
            raise Decline("nonuniform fold argument") from err
        return seed, seed_type

    def _infer(self, expr, env, ctx=()):
        """Return a pair (normal value, normal type) without erasing any checks."""
        self.budget.tick()
        # Syntactically closed expressions can be checked and cached under
        # the empty term context. Never erase their universe scope. For
        # an open expression keep the entire dependent local telescope.
        if ctx and self.raw.widths_expr[expr] == 0:
            ctx = ()
        key = expr, env, self._scope(expr, ctx)
        if key in self.typed:
            return self.typed[key]
        if len(ctx.runs if isinstance(ctx, _Runs) else ctx) > self.context_limit:
            raise _ContextLimit("binder depth")
        form = self.raw.exprs[expr]
        nf = self.nf
        match form:
            case ("byteArrayVal", digits):
                from byte_literals import literal
                value, ty = literal(self, digits)
            case ("strVal", text):
                from string_literals import literal
                value, ty = literal(self, text)
            case ("natVal", n):
                require(len(n) <= 256, "natural decimal budget")
                value, ty = self.literal(int(n))
            case ("sort", i):
                u = self.level(i, env)
                value, ty = nf.make("Sort", u), nf.make("Sort", u.succ())
            case ("bvar", i):
                if i >= len(ctx):
                    raise Reject("free variable")
                # Both components were formed before introducing this binder.
                domain, assignment = ctx[-1 - i]
                ty = nf.lift(domain, i + 1)
                value = nf.make("V", i) if assignment is None else nf.lift(assignment, i + 1)
            case ("const", name, indices):
                value, ty = self.constant(name, tuple(self.level(i, env) for i in indices))
            case ("proj", name, index, expr_id):
                obj, obj_type = yield self._infer(expr_id, env, ctx)
                ty = field_type(nf, name, index, obj, obj_type)
                value = project(nf, name, index, obj)
            case ("app", fn, arg):
                args = [arg]
                while (len(args) < 12 and self.raw.exprs[fn][0] == "app"
                       and (fn, env, self._scope(fn, ctx)) not in self.typed):
                    self.budget.tick()
                    _, fn, arg = self.raw.exprs[fn]
                    args.append(arg)
                f, fty = yield self._infer(fn, env, ctx)
                if (len(args)==2 and getattr(self,"_deep_scope",False)
                        and self._long_binary(fn, args[1])):
                    value,ty=yield self._fold_fixed(fn,f,fty,args,env,ctx)
                elif self._checked_default(fn, args):
                    # The second argument is a prior checked constant with
                    # exactly the closed annotation of this projection.
                    # Its value is unused; check the payload at this level.
                    domain, _ = nf._function(fty)
                    value, actual = yield self._infer(args[1], env, ctx)
                    nf.equal_types(domain,actual,ctx)
                    ty = domain
                elif len(args) == 1:
                    pi = nf.nodes[fty]
                    if pi[0] != "Pi":
                        raise Reject("applied a non-function")
                    leaf = args[0]
                    if (not ctx and self.raw.exprs[leaf][:2] == ("app", fn)
                            and self._unary_constructor(fn, f, pi)):
                        # Every edge repeats the same checked C : T -> T at
                        # a fixed universe assignment. No intervening binders
                        # or changes of type are possible. Check the actual
                        # leaf once, counting each traversed edge.
                        count, leaf = self._chain(fn, leaf)
                        x, xty = yield self._infer(leaf, env, ())
                        nf.equal_types(pi[1], xty, ())
                        ty = pi[1]
                        value = nf.copies(f, x, count)
                    else:
                        x, xty = yield self._infer(leaf, env, ctx)
                        nf.equal_types(pi[1], xty, ctx)
                        ty = nf.instantiate(pi[2], x)
                        explicit = (not ctx and not nf.need[x] and self.raw.exprs[fn] ==
                                    ("const", ("String", "ofList"), ()))
                        if explicit:
                            # Scheduling only. All arguments have checked
                            # types and the actual function is retained.
                            self.budget.saw_closed_list = True
                        if explicit and self.expand_strings:
                            from string_literals import apply_builder
                            value = apply_builder(self, f, x)
                        else:
                            value = nf.apply(f, x)
                else:
                    ty, xs, window = fty, [], []
                    independent = None
                    for arg in reversed(args):
                        if nf.nodes[ty][0] != "Pi":
                            ty = nf.instantiate_many(ty, window)
                            window = []
                        pi = nf.nodes[ty]
                        if pi[0] != "Pi":
                            raise Reject("applied a non-function")
                        domain = nf.instantiate_many(pi[1], window)
                        if (len(args) == 2 and xs and nf.allow_suspension
                                and self.raw.exprs[arg][0] == "app"
                                and nf.nodes[f][0] == "Lam"
                                and nf.nodes[domain][0] == "Rigid"
                                and nf.nodes[fty][1] == domain == pi[2]
                                and nf.nodes[xs[0]][0] == "Rigid"
                                and nf.nodes[xs[0]][1] in self.raw.constructors):
                            # Only the actual checked first argument may
                            # expose the remaining constant function.
                            branch = nf.nodes[nf.apply(f, xs[0])]
                            if (branch[0] == "Lam" and branch[1] == domain
                                    and not nf.support[branch[2]] & 1):
                                arg_ty = yield self._type_only(arg, env, ctx)
                                nf.equal_types(domain, arg_ty, ctx)
                                independent = nf.instantiate_many(branch[2], (None,))
                                ty = pi[2]
                                window.append(None)
                                break
                        delayed = (self._callback(arg) if arg != args[0]
                                   and self.raw.widths_expr[args[0]] else None)
                        if delayed is not None:
                            x, xty = delayed
                        else:
                            x, xty = yield self._infer(arg, env, ctx)
                        nf.equal_types(domain, xty, ctx)
                        xs.append(x)
                        window.append(x)
                        ty = pi[2]
                    ty = nf.instantiate_many(ty, window)
                    value = independent if independent is not None else nf.apply_many(f, xs)
            case ("lam" | "forallE", domain, body):
                d, dty = yield self._infer(domain, env, ctx)
                u = nf.sort(dty)
                b, bty = yield self._infer(body, env, _extend(ctx, (d, None)))
                if form[0] == "lam":
                    value = nf.make("Lam", d, b)
                    ty = nf.make("Pi", d, bty)
                else:
                    if self.prove_apart and nf.nodes[bty][0] != "Sort":
                        from apart import certify
                        certify(self, bty, None, _extend(ctx, (d, None)))
                    v = nf.sort(bty)
                    value = nf.make("Pi", d, b)
                    ty = nf.make("Sort", u.imax(v))
            case ("letE", annotation, rhs, body):
                d, dty = yield self._infer(annotation, env, ctx)
                nf.sort(dty)
                x, xty = yield self._infer(rhs, env, ctx)
                nf.equal_types(d, xty, ctx)
                b, bty = yield self._infer(body, env, _extend(ctx, (d, x)))
                value, ty = nf.instantiate(b, x), nf.instantiate(bty, x)
            case _:
                raise Decline("unsupported term")
        if max(nf.need[value], nf.need[ty]) > len(ctx):
            raise Decline("inconsistent scope")
        self.typed[key] = value, ty
        return value, ty

    def _deep_lets(self, expr):
        # Restrict the fast path to closed, straight-line telescopes.
        # Short telescopes keep their ordinary lazy evaluation order.
        if self.raw.widths_expr[expr]:
            return False
        for _ in range(128):
            self.budget.tick()
            node = self.raw.exprs[expr]
            if node[0] != "letE":
                return False
            expr = node[3]
        return True

    def _closed_lets(self, expr, env):
        """Evaluate checked assignments left to right in their own prefix.

        Once the last closed slot is a fixed point of an identical
        one-variable assignment, subsequent copies have the same typing
        derivation by weakening. Each still adds one logical binder.
        """
        nf = self.nf
        ctx = ()
        previous = None
        fixed = False
        while (node := self.raw.exprs[expr])[0] == "letE":
            self.budget.tick()
            if len(ctx.runs if isinstance(ctx, _Runs) else ctx) > self.context_limit:
                raise _ContextLimit("binder depth")
            _, annotation, rhs, expr = node
            if not fixed or previous != (annotation, rhs):
                d, dty = yield self._infer(annotation, env, ctx)
                nf.sort(dty)
                x, xty = yield self._infer(rhs, env, ctx)
                nf.equal_types(d, xty, ctx)
                require(not (nf.need[d] or nf.need[x]), "open let assignment")
                fixed = (bool(ctx) and ctx[-1] == (d, x)
                         and self.raw.widths_expr[annotation] <= 1
                         and self.raw.widths_expr[rhs] <= 1)
                previous = annotation, rhs
            ctx = _extend(ctx, (d, x))
        result, ty = yield self._infer(expr, env, ctx)
        require(not (nf.need[result] or nf.need[ty]), "open let result")
        return result, ty

    def _long_uniform_let(self, expr, annotation):
        if self.raw.widths_expr[annotation]:
            return False
        for _ in range(96):
            self.budget.tick()
            item = self.raw.exprs[expr]
            if item[:2] != ("letE", annotation):
                return False
            expr = item[3]
        return True

    def _type_only(self, expr, env, ctx=()):
        """Synthesize a declaration body's type, without requiring its value.

        For an application the result type is the Pi codomain after
        substitution. If the codomain is closed, checking an argument's
        type suffices. A dependent application still requests the full
        normalized value. Neither branch can skip checking the argument.
        """
        self.budget.tick()
        if ctx and self.raw.widths_expr[expr] == 0:
            ctx = ()
        key = expr, env, self._scope(expr, ctx)
        if key in self.typed:
            return self.typed[key][1]
        if key in self.inferred_types:
            return self.inferred_types[key]
        if len(ctx.runs if isinstance(ctx, _Runs) else ctx) > 96:
            raise _ContextLimit("binder depth")
        nf = self.nf
        form = self.raw.exprs[expr]
        if form[0] == "lam":
            d, dty = yield self._infer(form[1], env, ctx)
            nf.sort(dty)
            bty = yield self._type_only(form[2], env, _extend(ctx, (d, None)))
            ty = nf.make("Pi", d, bty)
        elif form[0] == "letE" and not ctx and self._deep_lets(expr):
            value, ty = yield self._closed_lets(expr, env)
            self.typed[key] = value, ty
        elif form[0] == "letE":
            # A let introduces a checked local assignment. Only its
            # resulting type escapes when the caller requests no value.
            # Keep the actual RHS in the telescope so dependent uses can
            # still inspect it and discharge the binder on exit.
            _, annotation, rhs, body = form
            d, dty = yield self._infer(annotation, env, ctx)
            nf.sort(dty)
            if (self.retry_lets and nf.nodes[d][0] == "Pi" and not nf.need[d]
                    and self._long_uniform_let(expr, annotation)):
                # Prove the stronger statement with arbitrary locals of the
                # common closed type. Each RHS checks in the *preceding*
                # context. By substitution this also holds for the original
                # let chain, provided the final type has no free variables.
                # A conversion needing a particular assignment must decline.
                self.budget.pending_application = True
                cursor = expr
                while self.raw.exprs[cursor][:2] == ("letE", annotation):
                    self.budget.tick()
                    _, _, arg, cursor = self.raw.exprs[cursor]
                    xty = yield self._type_only(arg, env, ctx)
                    nf.equal_types(d, xty, ctx)
                    ctx = _extend(ctx, (d, None))
                ty = yield self._type_only(cursor, env, ctx)
                require(not nf.need[ty], "dependent residual of uniform lets")
            else:
                x, xty = yield self._infer(rhs, env, ctx)
                nf.equal_types(d, xty, ctx)
                bty = yield self._type_only(body, env, _extend(ctx, (d, x)))
                ty = nf.instantiate(bty, x)
        elif form[0] == "app":
            # Keep argument indices in a bounded list rather than one
            # suspended generator per binary application in the spine.
            args = []
            head = expr
            while self.raw.exprs[head][0] == "app":
                self.budget.tick()
                if len(args) == 96:
                    _, ty = yield self._infer(expr, env, ctx)
                    return ty
                _, head, x = self.raw.exprs[head]
                args.append(x)
            raw_head = self.raw.exprs[head]
            if raw_head[0] == "const":
                if (not ctx and len(args) == 1 and not raw_head[2]
                        and self.raw.exprs[args[0]][:2] == ("app", head)
                        and raw_head[1] in self.raw.constructors
                        and raw_head[1] != ("Nat", "succ")):
                    # This path returns a type only after the full constructor
                    # check. It never publishes a type-only guess as a value.
                    _, ty = yield self._infer(expr, env, ctx)
                    return ty
                recursor = self.raw.recursors.get(raw_head[1])
                if recursor is not None and recursor[0]["isK"]:
                    # Replay the existing reflexive-index guard even when
                    # only the type of this direct elimination is requested.
                    _, ty = yield self._infer(expr, env, ctx)
                    return ty
                # A previous declaration's complete type is sufficient
                # for checking this application. Its value is only needed
                # when the enclosing expression requests reduction.
                _, name, indices = raw_head
                decl = self.known.get(name)
                if decl is None:
                    raise Reject("undeclared constant")
                if len(indices) != len(decl.params):
                    raise Reject("wrong universe arity")
                levels = tuple(self.level(i, env) for i in indices)
                scope = tuple(zip(decl.params, levels))
                ty = yield self._replay(decl.annotation, scope)
            else:
                ty = yield self._type_only(head, env, ctx)
            # Each domain is checked in source order. The window of
            # preceding arguments is substituted only into the domain
            # currently needed and into the final residual type.
            window = []
            for arg in reversed(args):
                if nf.nodes[ty][0] != "Pi" or len(window) == 12:
                    ty = nf.instantiate_many(ty, window)
                    window = []
                pi = nf.nodes[ty]
                if pi[0] != "Pi":
                    if self.prove_apart:
                        from apart import certify
                        certify(self, ty, None, ctx)
                    raise Reject("applied a non-function")
                domain = nf.instantiate_many(pi[1], window)
                if nf.support[pi[2]] & 1:
                    value, arg_ty = yield self._infer(arg, env, ctx)
                else:
                    value = None
                    # An already checked constant used at a
                    # nondependent argument needs its complete
                    # instantiated annotation, but no body replay.
                    atom = self.raw.exprs[arg]
                    if atom[0] == "const":
                        _, name, indices = atom
                        prior = self.known.get(name)
                        if prior is None:
                            raise Reject("undeclared constant")
                        if len(indices) != len(prior.params):
                            raise Reject("wrong universe arity")
                        us = tuple(self.level(i, env) for i in indices)
                        arg_ty = yield self._replay(prior.annotation, tuple(zip(prior.params, us)))
                    else:
                        arg_ty = yield self._type_only(arg, env, ctx)
                if self.prove_apart and domain != arg_ty:
                    from apart import certify
                    certify(self, domain, arg_ty, ctx)
                nf.equal_types(domain, arg_ty, ctx)
                window.append(value)
                ty = pi[2]
            ty = nf.instantiate_many(ty, window)
        else:
            _, ty = yield self._infer(expr, env, ctx)
            return ty
        require(nf.need[ty] <= len(ctx), "inconsistent scope")
        self.inferred_types[key] = ty
        return ty

    def checkpoint(self):
        """Record the lengths of insertion-ordered, append-only caches."""
        nf = self.nf
        maps = (self.levels, self.constants, self.typed, self.replayed,
                self.inferred_types, nf.ids, nf.edits, nf.lifts, nf.multi,
                nf.apps, nf.split_cache, nf.rigid_types, nf.unit_types)
        return ([(d, len(d)) for d in maps], len(nf.nodes), nf.proof_step,
                len(self.numerals), self.byte_encoding)

    def rewind(self, marker):
        """Keep the old safe prefix. Never refund work or lower the peak."""
        nf = self.nf
        maps, size, proof, literals, encoding = marker
        self.budget.peak_nodes = max(self.budget.peak_nodes, len(nf.nodes))
        for d, n in maps:
            while len(d) > n:
                d.popitem()
        for seq in (nf.nodes, nf.heads, nf.lengths, nf.need, nf.support):
            del seq[size:]
        if not literals and self.numerals:
            del self.successor, self.nat_type
            self.numerals.clear()
        self.byte_encoding = encoding
        nf.proof_step = proof

    def _different_indices(self, target, inferred):
        """A narrow negative certificate for a closed string equality.

        Require the same rigid family, universe, String type and left
        parameter. Both final indices must come from actual canonical
        expansion in this pass. Never reason from a failed reduction,
        a projection, or mismatching opaque heads.
        """
        if not self.verified_strings:
            return False
        from families import split
        h, x = split(target, self.nf)
        g, y = split(inferred, self.nf)
        if (h != g or h[:2] != ("Rigid", ("Eq",)) or len(x) != 3
                or len(y) != 3 or x[:2] != y[:2] or y[1] != y[2]
                or self.nf.nodes[x[0]] != ("Rigid", ("String",), ())):
            return False
        family = self.known.get(h[1])
        info = self.raw.families.get(h[1])
        if not info or not family or family.tag != "family":
            return False
        spec, ctors = info
        if (len(ctors) != 1 or not spec.get("isK")
                or spec.get("numParams") != 2 or spec.get("numIndices") != 1):
            return False
        a, b = (self.verified_strings.get(t) for t in (x[2], y[2]))
        return a is not None and b is not None and a != b

    def check(self, decl, values):
        # Only ordinary declaration checking permits suspended computation.
        # Constructor and family checks require their original strictness.
        self.nf.allow_suspension = not self.prove_apart
        clean = not (self.budget.pending_k or self.budget.pending_application)
        env = tuple(zip(decl.params, values))
        target, target_type = self.infer(decl.annotation, env)
        u = self.nf.sort(target_type)
        if decl.tag == "thm" and not u.zero:
            raise Reject("theorem statement must be a proposition")
        if decl.tag == "axiom" or decl.tag.startswith("quot:"):
            # Assumptions enter the signature only after their type has checked.
            return
        try:
            inferred = _drive(self._type_only(decl.value, env))
        except _ContextLimit:
            # Preserve every successful ordinary derivation. No budget or
            # cache rollback: previously completed subterms stay scoped.
            self.retry_lets = True
            try:
                inferred = _drive(self._type_only(decl.value, env))
            finally:
                self.retry_lets = False
        if (self.expand_strings and target != inferred
                and self._different_indices(target, inferred)):
            raise _DifferentIndices
        if self.expand_strings and target != inferred:
            from string_literals import different_payloads
            if different_payloads(self, target, inferred):
                raise _DifferentPayloads
        if (clean and self.budget.pending_application and target != inferred
                and decl.tag == "thm" and not decl.params):
            from folds import positive_index
            if positive_index(self, target, inferred):
                raise _PositiveIndex
        if self.prove_apart and target != inferred:
            from apart import certify
            certify(self, target, inferred, ())
        self.nf.equal_types(target, inferred)
        if decl.tag == "def" and not decl.params and self._map_type(target):
            self.saw_map = True


def _replay_identity(reader, decl, budget):
    """Prove a checked transparent sort endomorphism beta-reduces to id.

    Work on raw syntax. Under the outer lambda the only free slot is
    represented by None. Closures retain the environment of the argument,
    so traversing extra binders cannot capture its free variable. Any
    inconclusive step falls back to ordinary replay. This test never
    discharges an original type check or establishes recursor metadata.
    """
    if decl.tag != 'def' or not decl.params:
        return False
    syntax = reader.exprs
    rhs = syntax[decl.value]
    if (rhs[0] != 'lam' or syntax[rhs[1]][0] != 'sort'
            or syntax[decl.annotation] != ('forallE', rhs[1], rhs[1])):
        return False
    expr, env = rhs[2], (None,)
    args = []
    for _ in range(64):
        budget.tick()
        match syntax[expr]:
            case ('app', fn, x):
                args.append((x, env))
                expr = fn
            case ('lam', _, body) if args:
                expr, env = body, (args.pop(),) + env
            case ('letE', _, value, body):
                expr, env = body, ((value, env),) + env
            case ('bvar', i) if 0 <= i < len(env):
                closure = env[i]
                if closure is None:
                    return not args
                expr, env = closure
            case ('const', name, us) if args:
                if reader.replay_identities.get(name) != len(us):
                    return False
                expr, env = args.pop()
            case _:
                return False
    return False


class PassCache:
    """Small, per-stream cache for completed ordinary typing passes.

    The reader only appends syntax, and entries of known are immutable.
    Completed derivations are stable under adding a fresh name. Universe
    assignments remain in the expression cache keys, and a pass never
    crosses a change in the width or representation of its universe
    zero. Entries created in a guarded attempt remain private.
    """
    def __init__(self):
        self.slots = {}
        self.has_maps = False
        self.prefer_data = False

    def _data_trial(self, reader, known, budget, zero, decl, values):
        """Treat selected earlier definitions as opaque.

        A successful private derivation also holds after unfolding these
        constants. No negative answer may be inferred. Throw away this
        entire arena on failure, including new conversion guards, but
        never roll back ticks or arena high water marks.
        """
        guards = budget.pending_k, budget.pending_application
        trial = Pass(reader, known, budget, zero)
        trial.keep_data = True
        try:
            trial.check(decl, values)
        except (Decline, Reject):
            budget.pending_k, budget.pending_application = guards
            return None
        else:
            self.prefer_data = True
            return trial
        finally:
            budget.peak_nodes = max(budget.peak_nodes, len(trial.nf.nodes))
            trial.nf.constant = None

    def checked(self, reader, known, budget, zero, decl, values):
        """Preserve the first pass, including its negative certificates."""
        guarded = budget.pending_k or budget.pending_application or budget.abstracted
        budget.saw_delayed_projection = False
        try:
            return self._without_scalar(reader, known, budget, zero, decl, values)
        except (Decline, Reject):
            # With a suspended application even a Reject is inconclusive.
            # Only try to establish a positive result, in a private pass.
            if (guarded or not budget.saw_delayed_projection
                    or not budget.pending_application or budget.pending_k
                    or budget.abstracted or decl is None or decl.params
                    or decl.tag not in ("def", "thm", "opaque")
                    or budget.steps >= budget.limit):
                raise
            trial = Pass(reader, known, budget, zero)
            trial.nf.scalar_retry = True
            saved = budget.delays
            try:
                trial.check(decl, values)
                return trial
            except (Decline, Reject, RecursionError):
                budget.pending_k = False
                budget.pending_application = True
                budget.delays = saved
                budget.abstracted = False
            finally:
                budget.peak_nodes = max(budget.peak_nodes, len(trial.nf.nodes))
                trial.nf.constant = None
            raise

    def _without_scalar(self, reader, known, budget, zero, decl, values):
        """Retry after a short string literal or closed list builder.

        A failed expansion never implies rejection. Only a positive
        certificate of unequal checked indices can refute equality.
        A trial cannot publish delayed terms or partial cache entries.
        """
        inherited = budget.pending_k, budget.pending_application
        budget.saw_short_string = budget.saw_closed_list = False
        try:
            return self._ordinary(reader, known, budget, zero, decl, values)
        except Reject:
            # A failed ordinary conversion with an unresolved K reduction
            # is inconclusive. An isolated, strict ground replay may instead
            # produce an independent certificate of distinct indices.
            if (not any(inherited) and budget.pending_k and not budget.pending_application
                    and not budget.abstracted and decl is not None and decl.tag == "thm"
                    and not decl.params and not values and zero == Level(0, ())):
                from apart import replay
                trial = Pass(reader, known, budget, zero)
                if replay(trial, decl):
                    budget.pending_k, budget.pending_application = inherited
                    raise Reject("certified disjoint data at a reflexive eliminator") from None
            raise
        except _PositiveIndex:
            budget.pending_k, budget.pending_application = inherited
            raise Reject("positive natural index differs from zero") from None
        except Decline as failure:
            if (not (budget.saw_short_string or budget.saw_closed_list)
                    or decl is None or decl.params
                    or decl.tag != "thm" or isinstance(failure, _NormalLimit)):
                raise
            saved = budget.pending_k, budget.pending_application
            trial = Pass(reader, known, budget, zero)
            trial.expand_strings = True
            trial.verified_strings = {}
            try:
                trial.check(decl, values)
                return trial
            except _DifferentPayloads:
                budget.pending_k, budget.pending_application = inherited
                raise Reject("different verified byte sequences") from None
            except _DifferentIndices:
                # Do not discard guards inherited from earlier declarations.
                budget.pending_k, budget.pending_application = inherited
                raise Reject("different verified string indices") from None
            except (Decline, Reject, RecursionError):
                budget.pending_k, budget.pending_application = saved
            finally:
                budget.peak_nodes = max(budget.peak_nodes, len(trial.nf.nodes))
                trial.nf.constant = None
            raise

    def _ordinary(self, reader, known, budget, zero, decl, values):
        ground = decl is not None and decl.tag == "thm" and not decl.params
        preflight = self.prefer_data and ground
        if preflight:
            result = self._data_trial(reader, known, budget, zero, decl, values)
            if result is not None:
                return result
            self.prefer_data = False
        if self.has_maps and decl.tag == "thm" and not decl.params:
            # A proof that never needs delta-reduction of the earlier
            # maps is sufficient. A failed attempt proves nothing: discard
            # its entire private arena and retry with normal transparency.
            trial = self.slots.pop((zero,), None)
            if trial is None:
                trial = Pass(reader, known, budget, zero)
                trial.keep_maps = True
            guards = budget.pending_k, budget.pending_application
            try:
                trial.check(decl, values)
                return trial
            except (Reject, Decline):
                budget.peak_nodes = max(budget.peak_nodes, len(trial.nf.nodes))
                budget.pending_k, budget.pending_application = guards
                trial.nf.constant = None
                del trial
        region = self.slots.pop(zero, None)
        if region is not None:
            # Old nodes can consume space a fresh pass would have. Only
            # retry that particular failure. Keep every tick and the true
            # peak, and discard guards introduced by the abandoned attempt.
            guards = budget.pending_k, budget.pending_application
            marker = region.checkpoint() if not any(guards) else None
            try:
                region.check(decl, values)
                # An oversized check normally evicts the entire arena. When
                # a single declaration more than doubled it, the previous
                # entries still form a complete, admissible cache. Restore
                # precisely that prefix on publication. Neither the budget
                # nor the maximum memory observation is rolled back.
                transient = (budget.adaptive and budget.declarations >= 256
                             and marker is not None and marker[1] * 2 < len(region.nf.nodes)
                             and (len(region.nf.nodes) > 24576
                                  or len(region.typed) + len(region.inferred_types) > 32768))
                if (marker is not None and (budget.pending_k or budget.pending_application
                                           or transient)
                        and not region.nf.active_beta):
                    region._rewind = marker
                return region
            except _NormalLimit:
                budget.peak_nodes = max(budget.peak_nodes, len(region.nf.nodes))
                budget.pending_k, budget.pending_application = guards
                region.nf.constant = None  # invalidate the discarded link
                del region
        fresh = Pass(reader, known, budget, zero)
        guards = budget.pending_k, budget.pending_application
        try:
            fresh.check(decl, values)
        except _NormalLimit:
            finite = (budget.adaptive and decl.tag == "def" and not decl.params
                      and ("Nat","decidableForallFin") in known and not any(guards)
                      and not budget.abstracted)
            if (not ground or preflight) and not finite:
                raise
            budget.peak_nodes = max(budget.peak_nodes, len(fresh.nf.nodes))
            fresh.nf.constant = None
            budget.pending_k, budget.pending_application = guards
        else:
            return fresh
        # Let the failed traceback go before constructing another arena.
        del fresh
        if finite:
            from finite import retry
            decision = retry(reader,known,budget,zero,decl,values)
            if decision is not None:
                return decision
            raise _NormalLimit("normal term budget")
        trial = self._data_trial(reader, known, budget, zero, decl, values)
        if trial is None:
            from circuit import different_heads
            if different_heads(reader, known, budget, zero, decl):
                raise Reject("incompatible blocked data heads")
            from branches import different_front
            if different_front(reader, known, budget, zero, decl):
                raise Reject("incompatible first elements")
            raise _NormalLimit("normal term budget")
        return trial

    def keep(self, region):
        if region.keep_data or region.expand_strings:
            return
        self.has_maps |= region.saw_map
        nf, budget = region.nf, region.budget
        # The caller has recorded any proof obligation of this declaration.
        # Keep its guards active in the shared budget until the declaration
        # completes. Only entries preceding the operation can be published.
        if hasattr(region, "_rewind"):
            region.rewind(region._rewind)
            del region._rewind
            self.slots[region.zero] = region
            return
        # Proof-sensitive conversion is safe to retain at ground width
        # and when all assignments were checked simultaneously. Keep
        # individual positive-width regions isolated after a proof step.
        if (budget.pending_k or budget.pending_application
                or (nf.proof_step and isinstance(region.zero, Level) and region.zero.offsets)
                or nf.active_beta or len(nf.nodes) > 24576
                or len(region.typed) + len(region.inferred_types) > 32768):
            return
        if len(self.slots) == 3:
            # Prefer retaining more instantiated signatures. Iteration order
            # breaks ties in favour of evicting the oldest entry.
            victim = min(self.slots, key=lambda key: len(self.slots[key].constants))
            del self.slots[victim]
        key = (region.zero,) if region.keep_maps else region.zero
        self.slots[key] = region

    def clear(self):
        self.slots.clear()
        self.prefer_data = False


def check(reader, stream, budget):
    """Decode a record once, preserving file-wide wire-error precedence.

    Even if the semantic pass stops early, consume the remaining bounded
    wire records. A malformed literal anywhere precedes a semantic error,
    exactly as when prevalidating the complete file. Only a wire rejection
    supersedes semantic guards. No semantic result is published early.
    """
    def verified():
        try:
            for _, item, _used in reader.validated(stream):
                yield item
        except Reject:
            budget.pending_k = budget.pending_application = False
            raise

    rows = verified()
    try:
        _check_declarations(reader, rows, budget)
    finally:
        first = reader.line
        for _ in rows:
            pass
        reader.line = first


# These tuples contain immutable canonical levels only. No file data,
# declaration names or proof decisions belong to the bounded universe widths.
@lru_cache(maxsize=9)
def _partition(width):
    return tuple(regions(width))


@lru_cache(maxsize=9)
def _combined(width):
    return simultaneous(width)


def _check_declarations(reader, rows, budget):
    from families import check_block
    from stream import Block
    known = {}
    cache = PassCache()
    quarantined = set()
    for decl in reader.declarations(rows):
        if isinstance(decl, Block):
            # Family validation stages fresh, pairwise distinct declarations
            # in its own passes. No existing constant, projection or recursor
            # changes meaning when a disjoint block succeeds. Do not share
            # its local passes or carry a conversion obligation across it.
            # A private callback has no free variables and predates
            # this block. Only a nonrecursive single family can use
            # such a representation. Any failed comparison in that
            # scope is inconclusive. Never publish a private arena.
            try:
                check_block(reader, decl.spec, known, budget, Pass)
                if budget.abstracted:
                    types = decl.spec["types"]
                    require(len(types) == 1 and not types[0]["isRec"]
                            and not types[0]["numNested"], "recursive callback block")
            except Reject as exc:
                if budget.abstracted:
                    raise Decline("unforced function in block") from exc
                raise
            finally:
                budget.abstracted = False
            if budget.pending_k or budget.pending_application:
                cache.clear()
            if reader.quotients:
                from quotients import NAMES
                if any(n in known and n not in reader.quotients for n in NAMES.values()):
                    raise Reject("quotient name already reserved")
            continue
        # Only raw syntax is authoritative. A cache miss replays it.
        # Keep the guard from a validated family block, if any. Pending
        # conversions created by this declaration are local to it; replaying
        # its raw type or transparent value will establish its own guard.
        inherited_guard = budget.pending_k
        inherited_application = budget.pending_application
        if decl.name in known or decl.name in quarantined:
            raise Reject("repeated declaration name")
        if decl.tag == "untrusted":
            # Partial and unsafe definitions cannot be dependencies of
            # safe declarations. Never install them, or inspect their
            # possibly recursive bodies. Such a file cannot be accepted.
            quarantined.add(decl.name)
            continue
        if decl.tag.startswith("quot:"):
            cache.clear()
            from quotients import check_signature
            check_signature(reader, known, decl)
        elif reader.quotients:
            from quotients import NAMES
            if decl.name in NAMES.values():
                raise Reject("quotient name already reserved")
        proof_step = False
        covered = False
        if len(decl.params) > 8:
            # A single derivation valid for all assignments is sufficient.
            # Never fall back to allocating a 2**width partition. A failed
            # uniform proof does not certify a failure in any one region.
            from guarded import symbolic
            zero, values = symbolic(len(decl.params), budget)
            uniform = Pass(reader, known, budget, zero)
            try:
                uniform.check(decl, values)
            except Reject as exc:
                raise Decline("inconclusive wide universe check") from exc
            budget.regions += 1
            budget.peak_nodes = max(budget.peak_nodes, len(uniform.nf.nodes))
            del uniform
            covered = True
        elif decl.params:
            # A single successful derivation using all zero/positive cases
            # at once implies each of its projections. A mismatch here
            # does not imply a mismatch in an individual region.
            zero, values = _combined(len(decl.params))
            try:
                region = cache.checked(reader, known, budget, zero, decl, values)
            except Reject:
                # No failed cache was published. Preserve spent ticks and
                # all guards while falling back to disjoint checking.
                pass
            else:
                cache.keep(region)
                budget.regions += zero.size
                budget.peak_nodes = max(budget.peak_nodes, len(region.nf.nodes))
                del region
                covered = True
        for zero, values in (() if covered else _partition(len(decl.params))):
            region = cache.checked(reader, known, budget, zero, decl, values)
            proof_step |= region.nf.proof_step
            cache.keep(region)
            budget.regions += 1
            budget.peak_nodes = max(budget.peak_nodes, len(region.nf.nodes))
            # Only the cache may hold this arena past the current region.
            # Otherwise the next check can build a second large arena
            # before rebinding the local and releasing the old one.
            del region
        if proof_step and decl.params:
            # Do not accept by treating a symbolic type as Prop only at
            # selected instantiations. Recheck with one uniform derivation.
            zero, values = _combined(len(decl.params))
            uniform = Pass(reader, known, budget, zero)
            try:
                uniform.check(decl, values)
            except Reject as exc:
                raise Decline("nonuniform proof conversion") from exc
            budget.peak_nodes = max(budget.peak_nodes, len(uniform.nf.nodes))
            del uniform
        # Only already validated, transparent identities of the exact shape
        # (fun T : Sort u => T) are safe to erase in recursor binder domains.
        if decl.tag == "def" and len(decl.params) == 1:
            rhs = reader.exprs[decl.value]
            if rhs[0] == "lam":
                domain = reader.exprs[rhs[1]]
                if (domain[0] == "sort" and reader.levels[domain[1]] == ("param", decl.params[0])
                        and reader.exprs[rhs[2]] == ("bvar", 0)
                        and reader.exprs[decl.annotation] == ("forallE", rhs[1], rhs[1])):
                    reader.sort_identities.add(decl.name)
                elif domain[0] == "sort" and reader.levels[domain[1]] == ("param", decl.params[0]):
                    # Record only the typed, transparent polymorphic function
                    # (fun (T : Sort u) (_ : T) => T) with its exact signature.
                    body = reader.exprs[rhs[2]]
                    typ = reader.exprs[decl.annotation]
                    if (body[0] == "lam" and reader.exprs[body[1]] == ("bvar", 0)
                            and reader.exprs[body[2]] == ("bvar", 1)
                            and typ[:2] == ("forallE", rhs[1])
                            and reader.exprs[typ[2]] == ("forallE", body[1], rhs[1])):
                        reader.type_defaults.add(decl.name)
                    elif (body[0] == "lam" and reader.exprs[body[1]][0] == "const"
                          and not reader.exprs[body[1]][2]
                          and reader.exprs[body[1]][1] in reader.families
                          and reader.exprs[body[2]] == ("bvar", 1)
                          and typ[:2] == ("forallE", rhs[1])
                          and reader.exprs[typ[2]] == ("forallE", body[1], rhs[1])):
                        if not hasattr(reader, "closed_defaults"):
                            reader.closed_defaults = {}
                        reader.closed_defaults[decl.name] = body[1]
        if decl.tag.startswith("quot:"):
            cache.clear()
            reader.quotients.add(decl.name)
        if (not budget.pending_k and not budget.pending_application
                and not budget.abstracted and _replay_identity(reader, decl, budget)):
            reader.replay_identities[decl.name] = len(decl.params)
        known[decl.name] = decl
        budget.pending_k = inherited_guard
        budget.pending_application = inherited_application
        budget.declarations += 1
    require(not quarantined, "unverified partial or unsafe definitions")
