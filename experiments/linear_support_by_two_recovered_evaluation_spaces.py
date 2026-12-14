"""Recognize concatenated evaluation spaces inside a supplied kernel.

Input consists of the ordered check matrix, a deterministic local basis
and the two outer dimensions.  No rotation of an evaluation symbol is
given to the verifier.  Exhaustive local steps are for short blocks.
"""

from dataclasses import dataclass, field
from itertools import product

from joint_cover_on_reindexed_demand_checks import basis, representatives


def units(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def irreducible(q, s):
    """First monic polynomial in little-endian coefficient order."""

    def divisible(h, g):
        h = list(h) + [1]
        for i in range(len(h) - 1, len(g) - 1, -1):
            for j, c in enumerate(g):
                p = i - len(g) + j
                h[p] = (h[p] - h[i] * c) % q
        return not any(h[: len(g)])

    for h in product(range(q), repeat=s):
        if h[0] and not any(
            divisible(h, g) for t in range(1, s // 2 + 1) for g in product(range(q), repeat=t)
        ):
            return h
    raise ValueError("no irreducible")


@dataclass(frozen=True)
class Layer:
    q: int
    blocks: int
    lifts: tuple
    degree_bound: int
    poly: tuple = field(init=False)

    def __post_init__(self):
        if not (
            self.q in (3, 5) and 1 <= self.degree_bound <= self.blocks <= self.q ** len(self.lifts)
        ):
            raise ValueError("invalid evaluation parameters")
        object.__setattr__(self, "poly", irreducible(self.q, len(self.lifts)))

    @property
    def size(self):
        return len(self.lifts)

    def vector(self, n):
        if not 0 <= n < self.q**self.size:
            raise ValueError("symbol out of range")
        return tuple(n // self.q**i % self.q for i in range(self.size))

    def mul(self, x, y):
        r = [0] * (2 * self.size - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                r[i + j] += a * b
        for j in reversed(range(self.size, len(r))):
            for i, c in enumerate(self.poly):
                r[j - self.size + i] -= c * r[j]
        return tuple(a % self.q for a in r[: self.size])

    def lift(self, x):
        return tuple(dot(x, y) % self.q for y in zip(*self.lifts, strict=True))

    def polynomial_rows(self):
        points = [self.vector(b) for b in range(self.blocks)]
        power = [self.vector(1)] * self.blocks
        for _ in range(self.degree_bound):
            for c in units(self.size):
                yield tuple(self.mul(c, v) for v in power)
            power = [self.mul(x, y) for x, y in zip(power, points, strict=True)]

    def generate(self, rotations):
        if len(rotations) != self.blocks or not all(any(x) for x in rotations):
            raise ValueError("zero or absent rotation")
        return [
            tuple(z for v, a in zip(row, rotations, strict=True) for z in self.lift(self.mul(v, a)))
            for row in self.polynomial_rows()
        ]

    def recover(self, checks):
        """Solve the inclusion equations over the base prime, then join supports."""
        width = self.blocks * self.size
        length = len(self.lifts[0])

        def constraints():
            for row in self.polynomial_rows():
                cols = [[self.lift(self.mul(x, e)) for e in units(self.size)] for x in row]
                for h in checks:
                    yield tuple(
                        dot(h[i * length : (i + 1) * length], w) % self.q
                        for i, c in enumerate(cols)
                        for w in c
                    )

        generators = basis(self.q, constraints(), width)
        coeffs = [
            tuple(g[j : j + self.size] for j in range(0, width, self.size)) for g in generators
        ]
        answer = (self.vector(0),) * self.blocks
        for i in range(self.blocks):
            if any(answer[i]):
                continue
            g = next((candidate for candidate in coeffs if any(candidate[i])), None)
            if g is None:
                return None
            # At most i+1 bad scalars, including zero. At i=D-1 use
            # only previously active coordinates. With D=|field| a
            # separate start from the final generator avoids a tie.
            for a in range(1, self.q**self.size):
                scale = self.vector(a)
                proposed = tuple(
                    tuple((x + y) % self.q for x, y in zip(v, self.mul(scale, c), strict=True))
                    for v, c in zip(answer, g, strict=True)
                )
                if all(any(t) for t in proposed[: i + 1]):
                    answer = proposed
                    break
            else:
                # Reverse the roles. Exactly as many scalars can be bad
                # as there are nonzero coordinate constraints, so if all
                # nonzero scalars fail the new generator itself works.
                assert all(any(t) for t in g[: i + 1])
                answer = g
        assert all(not dot(h, row) % self.q for row in self.generate(answer) for h in checks)
        return answer


def dual_distance(q, rows, width):
    checks = basis(q, rows, width)
    if not checks:
        return width + 1
    return min(sum(bool(x) for x in v) for v in representatives(q, checks, width))


def certify(q, checks, blocks, base, lower, upper, low_degree, high_degree):
    """Return a positive support bound and recovered multipliers, or decline."""
    m = len(base) + len(lower) + len(upper)
    if not base or not lower or not upper or basis(q, base + lower + upper, m):
        raise ValueError("expected a full nested basis")
    if any(len(h) != m * blocks for h in checks):
        raise ValueError("wrong word length")
    if any(dot(h[i * m : (i + 1) * m], b) % q for h in checks for i in range(blocks) for b in base):
        return None
    layers = [Layer(q, blocks, lower, low_degree), Layer(q, blocks, upper, high_degree)]
    a, b = (l.recover(checks) for l in layers)
    if a is None or b is None:
        return None
    d0 = dual_distance(q, base, m)
    d1 = dual_distance(q, base + lower, m)
    return min(d0 * (low_degree + 1), d1 * (high_degree + 1)), a, b
