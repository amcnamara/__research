"""Universal first-success lists for an ordered binary guard system.

Controls are ordered by (weight, integer). Boundary variables have the
target bits first, followed by the guard constants in the supplied order.
Rows in this module are linear masks. Constants are supplied at query time.
"""

from math import comb


def parity_map(rows, x):
    return sum(((m & x).bit_count() & 1) << i for i, m in enumerate(rows))


def priority(z):
    return z.bit_count(), z


def toggle(poly, mask, var):
    """Substitute u <- u + mask*x in a multilinear ANF, x fresh."""
    out = set(poly)
    for term in poly:
        moved = term & mask
        sub = moved
        while sub:
            out.symmetric_difference_update([(term ^ sub) | var])
            sub = (sub-1) & moved
    return frozenset(out)


def accept(poly, boundary):
    return sum((boundary & t) == t for t in poly) % 2


def first_basis(items):
    """Keep original rows of the first independent subsequence."""
    pivots = {}
    saved = []
    for z, poly in sorted(items, key=lambda p: priority(p[0])):
        p = set(poly)
        while p:
            pivot = max(p)
            if pivot in pivots:
                p.symmetric_difference_update(pivots[pivot])
            else:
                pivots[pivot] = p
                saved.append((z, poly))
                break
    return saved


def bound(i, k):
    return sum(comb(i+k, j) for j in range(k+1))


class First:
    def __init__(self, guards, readouts):
        n, k = len(guards), len(readouts)
        if any(m < 0 or m >= 1 << n or m % (2 << i) for i, m in enumerate(guards)):
            raise ValueError('bad order')
        if any(m < 0 or m >= 1 << n for m in readouts):
            raise ValueError('bad test')
        self.a, self.b = list(guards), list(readouts)
        self.levels = [[(0, frozenset(range(1 << k)))]]
        self.columns = []
        for i in range(n):
            move = parity_map(self.b+self.a[:i], 1 << i)
            self.columns.append(move)
            old = self.levels[-1]
            new = [(z | (1 << i), toggle(f, move, 1 << (k+i))) for z, f in old]
            self.levels.append(first_basis(old+new))
            assert len(self.levels[-1]) <= bound(i+1, k)

    def solve(self, i, a, t):
        """Return the very first *word* for the prefix at constants a, target t."""
        k = len(self.b)
        if not (0 <= t < 1 << k and 0 <= i <= len(self.a) and 0 <= a < 1 << i):
            raise ValueError('bad boundary')
        u = (a << k) | t
        for z, f in self.levels[i]:
            if accept(f, u):
                assert parity_map(self.b, z) == t and z & (a ^ parity_map(self.a, z)) == z
                return z
        return None

    def walk(self, word, a, t):
        """Normalize each prefix, leaving an entire feasible word at every cut."""
        assert word < 1 << len(self.a)
        assert word & (parity_map(self.a, word) ^ a) == word
        assert parity_map(self.b, word) == t
        yield word
        for i in range(1, len(self.a)+1):
            suffix = word & -(1 << i)
            alpha = (a ^ parity_map(self.a, suffix)) & ((1 << i)-1)
            head = self.solve(i, alpha, t ^ parity_map(self.b, suffix))
            assert head is not None
            word = head | suffix
            yield word

    def moves(self, output):
        """A superset of all possible nonzero steps, in any target fiber."""
        result = set()
        for i in range(len(self.a)):
            old = {parity_map(output, z) for z, _ in self.levels[i]}
            new = {parity_map(output, z) for z, _ in self.levels[i+1]}
            column = parity_map(output, 1 << i)
            for u in old:
                for v in new:
                    result.update((u ^ v, u ^ v ^ column))
        result.discard(0)
        return result
