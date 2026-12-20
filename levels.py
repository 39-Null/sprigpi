"""Exact Lean levels, restricted to one zero/positive region at a time."""

from itertools import product
from typing import NamedTuple


class Level(NamedTuple):
    """max(floor, x[i] + offsets[i] for i with offsets[i] > 0).

    A region substitutes u[i] := 0 or u[i] := 1 + x[i], x[i] arbitrary
    in Nat. Thus a zero *offset* can mean absent, with no ambiguity.
    All entries in one checking pass have the same width.
    """
    floor: int
    offsets: tuple[int, ...]

    @property
    def zero(self):
        return self.floor == 0 and not any(self.offsets)

    def succ(self):
        # If a symbolic summand dominates the floor it will still dominate it.
        return canonical(self.floor + 1, tuple(n + 1 if n else 0 for n in self.offsets))

    def join(self, other):
        offsets = tuple(max(a, b) for a, b in zip(self.offsets, other.offsets, strict=True))
        return canonical(max(self.floor, other.floor), offsets)

    def imax(self, other):
        # In a fixed region no expression can vary between zero and positive.
        return other if other.zero else self.join(other)


def canonical(floor, offsets):
    if floor <= max(offsets, default=0):
        floor = 0
    return Level(floor, offsets)


def regions(n):
    """Yield the zero level and an ordered substitution for each disjoint case."""
    zero = Level(0, (0,) * n)
    params = tuple(Level(0, (0,) * i + (1,) + (0,) * (n - i - 1)) for i in range(n))
    for mask in product((False, True), repeat=n):
        yield zero, tuple(params[i] if present else zero for i, present in enumerate(mask))
