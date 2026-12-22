"""Exact Lean levels, restricted to one zero/positive region at a time."""

from itertools import product
from functools import lru_cache
from dataclasses import dataclass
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

    @property
    def may_zero(self):
        return self.zero

    def succ(self):
        # If a symbolic summand dominates the floor it will still dominate it.
        return canonical(self.floor + 1, tuple(n + 1 if n else 0 for n in self.offsets))

    def join(self, other):
        if type(other) is not Level or len(other.offsets) != len(self.offsets):
            raise ValueError("mixed level representations or widths")
        offsets = tuple(max(a, b) for a, b in zip(self.offsets, other.offsets, strict=True))
        return canonical(max(self.floor, other.floor), offsets)

    def imax(self, other):
        if type(other) is not Level or len(other.offsets) != len(self.offsets):
            raise ValueError("mixed level representations or widths")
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


class Spectrum(NamedTuple):
    """A level evaluated in all regions at once, with a fixed region ordering.

    In a generic conversion judgment a proposition must be in Prop for every
    valuation. It is not sufficient for different conversion rules to apply
    in different regions. This representation keeps the decisions uniform.
    """
    parts: tuple[Level, ...]

    @property
    def zero(self):
        return all(part.zero for part in self.parts)

    @property
    def may_zero(self):
        return any(p.zero for p in self.parts)

    @property
    def size(self):
        return len(self.parts)

    def succ(self):
        return Spectrum(tuple(x.succ() for x in self.parts))

    def join(self, other):
        if type(other) is not Spectrum or len(other.parts) != len(self.parts):
            raise ValueError("mixed level representations or widths")
        return Spectrum(tuple(x.join(y) for x, y in zip(self.parts, other.parts, strict=True)))

    def imax(self, other):
        if type(other) is not Spectrum or len(other.parts) != len(self.parts):
            raise ValueError("mixed level representations or widths")
        return Spectrum(tuple(x.imax(y) for x, y in zip(self.parts, other.parts, strict=True)))


@lru_cache(maxsize=9)
def simultaneous(n):
    """The same canonical level algebra, retaining the entire partition."""
    if n >= 4:
        return _columns(n)
    cases = tuple(regions(n))
    zero = Spectrum(tuple(z for z, _ in cases))
    return zero, tuple(Spectrum(tuple(env[i] for _, env in cases)) for i in range(n))

# For four to eight binders the same zero/positive regions fit in a
# compact column representation. A column has a 32-bit lane per region,
# ordered like regions(n). Bit 31 is always clear in a stored lane. It
# acts as a borrow guard in comparisons. Lanes have no carry into their
# neighbours. Zero-valued offsets mean an absent symbolic summand.


@lru_cache(maxsize=9)
def _ones(width):
    if not 0 <= width <= 8:
        raise ValueError("unsupported packed width")
    return ((1 << (32 * (1 << width))) - 1) // ((1 << 32) - 1)


def _choose(high):
    # A set guard bit becomes 31 data bits in that lane.
    return high - (high >> 31)


def _maximum(a, b, high):
    # (a | high) - b has its guard set iff a >= b in each lane.
    mask = _choose(((a | high) - b) & high)
    return b ^ ((a ^ b) & mask)


def _positive(value, one):
    high = one << 31
    return ((value | high) - one) & high


@dataclass(frozen=True, slots=True)
class Columns:
    floor: int
    offsets: tuple[int, ...]

    @property
    def zero(self):
        return self.floor == 0 and not any(self.offsets)

    @property
    def may_zero(self):
        one = _ones(len(self.offsets))
        occupied = self.floor
        for col in self.offsets:
            occupied |= col
        return _positive(occupied, one) != (one << 31)

    @property
    def size(self):
        return 1 << len(self.offsets)

    def succ(self):
        one = _ones(len(self.offsets))
        high = one << 31
        # If a variable dominated the old floor, it also dominates its
        # successor. Only a zero lane with no variables needs a new one.
        occupied = 0
        cols = []
        for col in self.offsets:
            occupied |= col
            new = col + (_positive(col, one) >> 31)
            if new & high:
                raise ValueError("level exceeds packed lane")
            cols.append(new)
        needs = self.floor | _choose(high ^ _positive(occupied, one))
        new = self.floor + (_positive(needs, one) >> 31)
        if new & high:
            raise ValueError("level exceeds packed lane")
        return Columns(new, tuple(cols))

    def _max(self, other, conditional):
        if type(other) is not Columns or len(self.offsets) != len(other.offsets):
            raise ValueError("mixed level representations or widths")
        one = _ones(len(self.offsets))
        high = one << 31
        if conditional:
            present = other.floor
            for col in other.offsets:
                present |= col
            keep = _choose(_positive(present, one))
        else:
            keep = _choose(high)
        floor = _maximum(self.floor, other.floor, high) & keep
        cols = []
        for a, b in zip(self.offsets, other.offsets, strict=True):
            c = _maximum(a, b, high) & keep
            # Eliminate a floor if any symbolic term dominates it.
            floor &= ~_choose(((c | high) - floor) & high)
            cols.append(c)
        return Columns(floor, tuple(cols))

    def join(self, other):
        return self._max(other, False)

    def imax(self, other):
        return self._max(other, True)

    @property
    def parts(self):
        """Expand to the original representation for differential tests."""
        def lane(col, i):
            return (col >> (32 * i)) & 0xffffffff
        return tuple(Level(lane(self.floor, i), tuple(lane(c, i) for c in self.offsets))
                     for i in range(self.size))


@lru_cache(maxsize=9)
def _columns(n):
    _ones(n)
    zero = Columns(0, (0,) * n)
    values = []
    for j in range(n):
        mask = 1 << (n - j - 1)
        bits = sum(1 << (32*i) for i in range(1 << n) if i & mask)
        values.append(Columns(0, (0,)*j + (bits,) + (0,)*(n-1-j)))
    return zero, tuple(values)
