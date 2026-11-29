"""Pointwise generators of masks that cover every pattern on a few long addresses."""

from dataclasses import dataclass
from functools import cache
from itertools import product

from field_quotient_equivalence import dot, pow_field
from relative_quotient_padding import irreducible


@cache
def field_modulus(degree):
    return irreducible(degree)


@dataclass(frozen=True)
class UniversalMasks:
    bits: int
    width: int

    def __post_init__(self):
        if self.bits < 1 or self.width < 1:
            raise ValueError("Expected positive address length and certificate width")

    @property
    def bucket_degree(self):
        degree = 1
        pairs = self.width * (self.width - 1) // 2
        while (1 << degree) <= pairs * ((self.bits - 1) // degree):
            degree += 1
        return degree

    @property
    def power_degree(self):
        return self.width + self.bucket_degree

    def bucket(self, address, point):
        degree = self.bucket_degree
        mod = field_modulus(degree)
        pieces = (self.bits + degree - 1) // degree
        answer = 0
        for j in reversed(range(pieces)):
            answer = dot(answer, point, mod) ^ ((address >> (degree*j)) & ((1 << degree) - 1))
        return answer

    def value(self, seed, address):
        point, base, functional = seed
        index = self.bucket(address, point)
        power = pow_field(base, index, field_modulus(self.power_degree))
        return (power & functional).bit_count() & 1

    def seeds(self):
        return product(range(1 << self.bucket_degree), range(1 << self.power_degree),
                       range(1 << self.power_degree))

    def realizing_seed(self, pattern):
        """Find a member matching a specified short pattern without enumerating the address space."""
        if len(pattern) > self.width:
            raise ValueError("Pattern exceeds the certified width")
        sites = list(pattern)
        for point in range(1 << self.bucket_degree):
            indices = [self.bucket(i, point) for i in sites]
            if len(set(indices)) == len(indices):
                break
        else:
            raise AssertionError("Address separation failed")
        order = 1 << self.power_degree
        for base in range(order):
            vectors = [pow_field(base, index, field_modulus(self.power_degree)) for index in indices]
            span = {0}
            for vector in vectors:
                if vector in span:
                    break
                span |= {old ^ vector for old in span}
            if len(span) == 1 << len(pattern):
                break
        else:
            raise AssertionError("No independent field powers found")
        for functional in range(order):
            if all(((functional & v).bit_count() & 1) == bit
                   for v, bit in zip(vectors, pattern.values())):
                return point, base, functional
        raise AssertionError("Independent power vectors failed a binary pattern")


def find_change(size, reference, forbidden, decide, panel):
    """Use a complete panel to locate one small block by freeing intervals around a reference."""
    base = decide(reference.__contains__)
    excluded = []
    def can_change(omit):
        for mask in panel:
            def trial(i):
                if i in forbidden or any(a <= i < b for a, b in omit):
                    return i in reference
                return mask(i)
            if decide(trial) != base:
                return True
        return False

    if not can_change(excluded):
        return None
    keep = set()
    stack = [(0, size)]
    while stack:
        lo, hi = stack.pop()
        interval = (lo, hi)
        if can_change(excluded + [interval]):
            excluded.append(interval)
        elif hi - lo == 1:
            keep.add(lo)
        else:
            mid = (lo + hi) // 2
            stack.extend(((mid, hi), (lo, mid)))
    return frozenset(keep)
