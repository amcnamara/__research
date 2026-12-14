"""Couple full multiplier lists, preserving the exact law of either prime.
Each marker uses a different old vector, but both see the same two lists.
The local network has exponential size in symbol length, polynomial in D
for the logarithmic blocks of the generated family.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import product

import networkx as nx
from linear_support_by_two_recovered_evaluation_spaces import Layer


def transport(s, banned):
    """Return an integral table on pairs of nonzero symbols.
    banned consists of (digit on left, digit on right, forbidden left
    value, forbidden right value) for disjoint paired positions.
    """
    banned = tuple(banned)
    if (
        s < 1
        or any(
            not (0 <= i < s and 0 <= j < s and 0 <= u < 3 and 0 <= v < 5) for i, j, u, v in banned
        )
        or any(len({e[col] for e in banned}) != len(banned) for col in (0, 1))
    ):
        raise ValueError("digit pairing required")

    left, right = (tuple(product(range(q), repeat=s))[1:] for q in (3, 5))
    n, m = len(left), len(right)
    g = nx.DiGraph()
    for i, x in enumerate(left):
        g.add_edge("src", i, capacity=m)
        for j, y in enumerate(right):
            if all((x[r], y[t]) != (u, v) for r, t, u, v in banned):
                g.add_edge(i, ~j, capacity=min(n, m))
    for j in range(m):
        g.add_edge(~j, "end", capacity=n)
    value, flow = nx.maximum_flow(g, "src", "end", flow_func=nx.algorithms.flow.dinitz)
    if value != n * m:
        raise ArithmeticError("Hall deficit")
    table = tuple((left[i], right[~j], w) for i in range(n) for j, w in flow[i].items() if w)
    sums = (Counter(), Counter())
    for x, y, w in table:
        assert type(w) is int and w > 0
        sums[0][x] += w
        sums[1][y] += w
    assert sums == (Counter(dict.fromkeys(left, m)), Counter(dict.fromkeys(right, n)))
    return table


def quotient(layer, num, den):
    if not any(den):
        raise ZeroDivisionError("upper symbol")
    for i in range(layer.q**layer.size):
        x = layer.vector(i)
        if layer.mul(x, den) == num:
            return x
    raise ArithmeticError("symbol outside the field")


def interpolate(layer, values):
    """Nonzero prescribed prefix, polynomial nonzero on all D points.
    Use at most one extra degree. Return values and correction coefficient."""
    d = len(values)
    if not 0 < d < min(layer.blocks, layer.degree_bound) or not all(map(any, values)):
        raise ValueError("need d+1 complete coefficients and nonzero targets")

    def add(x, y, sign=1):
        return tuple((a + sign * b) % layer.q for a, b in zip(x, y, strict=True))

    alpha = tuple(layer.vector(i) for i in range(layer.blocks))
    f = [layer.vector(0)] * len(alpha)
    vanishing = [layer.vector(1)] * len(alpha)
    for i, target in enumerate(values):
        c = quotient(layer, add(target, f[i], -1), vanishing[i])
        for j in range(i, len(f)):
            f[j] = add(f[j], layer.mul(c, vanishing[j]))
            vanishing[j] = layer.mul(vanishing[j], add(alpha[j], alpha[i], -1))
    bad = {quotient(layer, add(layer.vector(0), f[j], -1), vanishing[j]) for j in range(d, len(f))}
    c = next(layer.vector(i) for i in range(layer.q**layer.size) if layer.vector(i) not in bad)
    for j in range(d, len(f)):
        f[j] = add(f[j], layer.mul(c, vanishing[j]))
    assert list(values) == f[:d] and all(map(any, f))
    return tuple(f), c


@dataclass(frozen=True)
class Arm:
    upper: Layer
    y: tuple  # constant lower+local section
    z: tuple  # upper coordinates in decomposition of ones

    @property
    def sites(self):
        ids = tuple(row.index(1) for row in self.upper.lifts)
        if len(set(ids)) != len(ids) or any(sum(map(abs, row)) != 1 for row in self.upper.lifts):
            raise ValueError("upper section must consist of distinct standard units")
        if not any(self.z) or self.word(self.z) != (1,) * len(self.y):
            raise ValueError("ones decomposition required")
        return {a: j for j, a in enumerate(ids)}

    def word(self, x):
        return tuple(
            (a + b) % self.upper.q for a, b in zip(self.y, self.upper.lift(x), strict=True)
        )

    def extend(self, head):
        return interpolate(self.upper, [quotient(self.upper, self.z, a) for a in head])


@dataclass(frozen=True)
class Draw:
    multipliers: tuple
    evaluations: tuple
    word: tuple
    correction: tuple


class Coupling:
    def __init__(self, d, three, five):
        self.arms = (three, five)
        self.d = d
        self.D = three.upper.blocks
        s = three.upper.size
        if (
            (three.upper.q, five.upper.q) != (3, 5)
            or s != five.upper.size
            or (self.D != five.upper.blocks or len(three.y) != len(five.y) or not 0 < d < self.D)
        ):
            raise ValueError("two aligned prints required")
        self.radix = (3**s - 1) * (5**s - 1)
        self.size = self.radix**self.D
        u, v = three.sites, five.sites
        self.banned = tuple(
            (u[i], v[i], -three.y[i] % 3, -five.y[i] % 5) for i in sorted(u.keys() & v.keys())
        )
        self.table = transport(s, self.banned)

    def pair(self, k, pad):
        if not 0 <= k < self.radix:
            raise ValueError("digit outside radix")
        if not pad:
            left, right = divmod(k, 5 ** self.arms[1].upper.size - 1)
            return self.arms[0].upper.vector(left + 1), self.arms[1].upper.vector(right + 1)
        for x, y, w in self.table:
            if k < w:
                return x, y
            k -= w
        raise ArithmeticError("missing weight")

    def independent(self, index):
        """Original complete-product enumeration, in paired mixed radix."""
        if not 0 <= index < self.size:
            raise ValueError("index outside enumeration")
        pairs = []
        for _ in range(self.D):
            index, k = divmod(index, self.radix)
            pairs.append(self.pair(k, False))
        return tuple(zip(*pairs, strict=True))

    def bounded(self, tape, bits):
        """Replace all complete cycles, retaining the independent tail."""
        if bits < 0 or not 0 <= tape < 2**bits:
            raise ValueError("tape does not fit")
        cycle, index = divmod(tape, self.size)
        if cycle == (2**bits) // self.size:
            return self.independent(index)
        return tuple(x.multipliers for x in self.at(index))

    def at(self, index):
        if not 0 <= index < self.size:
            raise ValueError("index outside coupling")
        pairs = []
        for i in range(self.D):
            index, k = divmod(index, self.radix)
            pairs.append(self.pair(k, i >= self.d))
        draws = []
        for j, arm in enumerate(self.arms):
            mult = [p[j] for p in pairs[: self.d]]
            f, c = arm.extend(mult)
            for i in range(self.d, self.D):
                mult.append(quotient(arm.upper, pairs[i][j], f[i]))
            word = tuple(
                y for a, b in zip(mult, f, strict=True) for y in arm.word(arm.upper.mul(a, b))
            )
            h = len(arm.y) * self.d
            assert word[:h] == (1,) * h
            draws.append(Draw(tuple(mult), f, word, c))
        assert all(x or y for x, y in zip(draws[0].word, draws[1].word, strict=True))
        return tuple(draws)


def small():
    cases = 0
    for s in (1, 2):
        for k in range(s + 1):
            for v in product(product(range(3), range(5)), repeat=k):
                table = transport(s, [(i, s - 1 - i, a, b) for i, (a, b) in enumerate(v)])
                for x, y, w in table:
                    assert all((x[i], y[s - 1 - i]) != z for i, z in enumerate(v))
                cases += 1
    assert cases == 257
    print("punctured integral transport checks", cases)


if __name__ == "__main__":
    small()
