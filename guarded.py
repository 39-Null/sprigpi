"""Guarded maxima for declarations with many universe parameters.

An atom (i, mask, h) contributes h + (u[i] - 1) on the support of
mask, and zero elsewhere. The mask requires all its bits to denote
positive parameters. i is itself a bit in the mask, or zero for a
constant h. Heights are positive. The empty maximum denotes zero.
"""
from dataclasses import dataclass, field

from stream import require


@dataclass(frozen=True, slots=True)
class Guarded:
    width: int
    atoms: tuple
    budget: object = field(compare=False, repr=False)

    @property
    def zero(self):
        return not self.atoms

    @property
    def may_zero(self):
        # The minimum is attained by setting every parameter to zero.
        return all(mask for _, mask, _ in self.atoms)

    def _same(self, other):
        require(isinstance(other, Guarded) and other.width == self.width
                and other.budget is self.budget, "mixed universe domains")

    def _make(self, items):
        # First merge identical supports. A term of greater or equal
        # height on a weaker guard covers a constant, or a term with
        # the same unbounded variable. Never drop a variable on the
        # strength of an unrelated one.
        table = {}
        tick = self.budget.tick
        for i, mask, h in items:
            tick()
            key = i, mask
            table[key] = max(h, table.get(key, 0))
            require(len(table) <= 1024, "universe support budget")
        groups = {}
        for (i, mask), h in table.items():
            groups.setdefault(i, []).append((mask, h))
        kept = []
        for i in sorted(groups, reverse=True):
            begin = len(kept) if i else 0
            for mask, h in sorted(groups[i]):
                # A subset is numerically no larger than a superset.
                for k in range(begin, len(kept)):
                    tick()
                    _, sub, height = kept[k]
                    if sub & mask == sub and height >= h:
                        break
                else:
                    kept.append((i, mask, h))
        return Guarded(self.width, tuple(kept), self.budget)

    def succ(self):
        # Even if no guard holds the successor must be at least one.
        return self._make([(0, 0, 1)] + [(i, m, h + 1) for i, m, h in self.atoms])

    def join(self, other):
        self._same(other)
        return self._make(self.atoms + other.atoms)

    def imax(self, other):
        self._same(other)
        if other.zero or self.zero:
            return other
        if not other.may_zero:
            return self.join(other)

        def terms():
            # imax(a,b) keeps b, and enables a precisely where b > 0.
            # A union of bit sets conjoins their positivity conditions.
            yield from other.atoms
            for support in sorted({m for _, m, _ in other.atoms}):
                for i, mask, h in self.atoms:
                    yield i, mask | support, h
        return self._make(terms())


def symbolic(width, budget):
    require(1 <= width <= 128, "symbolic universe width")
    zero = Guarded(width, (), budget)
    params = []
    for index in range(width):
        budget.tick()
        bit = 1 << index
        params.append(Guarded(width, ((bit, bit, 1),), budget))
    return zero, tuple(params)
