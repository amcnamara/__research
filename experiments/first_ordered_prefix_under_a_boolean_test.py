"""First feasible prefixes under an explicit multilinear Boolean test."""

from math import comb

from first_control_lists_for_ordered_affine_outputs import (
    First, first_basis, accept, parity_map)


def insert(p, term):
    if term in p:
        p.remove(term)
    else:
        p.add(term)


def multiply(a, b):
    p = set()
    for u in a:
        for v in b:
            insert(p, u | v)
    return frozenset(p)


def affine(mask, constant):
    return frozenset(([0] if constant else [])+
                     [1 << i for i in range(mask.bit_length()) if mask >> i & 1])


def replace(poly, i, form):
    bit = 1 << i
    out = set()
    for monomial in poly:
        if monomial & bit:
            for factor in form:
                insert(out, (monomial ^ bit) | factor)
        else:
            insert(out, monomial)
    return frozenset(out)


class Prefix:
    """The given truth polynomial includes any final requirements.

    solve(i,y) checks extension up through bit i-1 only. The caller checks
    whether the supplied suffix itself obeys its own remaining guards.
    """
    moves = First.moves

    def __init__(self, guards, test):
        n = len(guards)
        if any(m < 0 or m >= 1 << n or m % (2 << i) or b not in (0, 1)
               for i, (m, b) in enumerate(guards)):
            raise ValueError('unordered guard')
        if any(t < 0 or t >= 1 << n for t in test):
            raise ValueError('bad monomial')
        self.a = [m for m, _ in guards]
        self.constants = sum(b << i for i, (_, b) in enumerate(guards))
        self.test = frozenset(test)
        d = max((u.bit_count() for u in self.test), default=0)
        self.levels = [[(0, self.test)]] if test else [[]]
        for i, (mask, offset) in enumerate(guards):
            g = affine(mask, offset)
            candidates = [(z | (t << i), replace(p, i, g if t else ()))
                          for z, p in self.levels[-1] for t in (0, 1)]
            level = first_basis(candidates)
            assert len(level) <= sum(comb(n-i-1, j) for j in range(d+1))
            self.levels.append(level)

    def solve(self, i, y):
        if not (0 <= i <= len(self.a) and 0 <= y < 1 << len(self.a) and not y % (1 << i)):
            raise ValueError('bad boundary')
        for z, p in self.levels[i]:
            if accept(p, y):
                x = z | y
                assert z & (parity_map(self.a, x) ^ self.constants) == z
                assert accept(self.test, x)
                return z
        return None

    def walk(self, word):
        assert word < 1 << len(self.a)
        assert accept(self.test, word)
        assert word & (parity_map(self.a, word) ^ self.constants) == word
        yield word
        for i in range(1, len(self.a)+1):
            suffix = word & -(1 << i)
            head = self.solve(i, suffix)
            assert head is not None
            word = head | suffix
            yield word


def cube_pieces(bits, field_mul):
    """Branch on the first bit of each distinct-variable product in x^3.

    field_mul operates in a fixed binary basis. The output is (x,x^3).
    Yield the ANF of the branch condition and the affine output masks.
    """
    for fixed in range(1 << (bits-1)):
        poly = frozenset([0])
        for i in range(bits-1):
            poly = multiply(poly, affine(1 << i, 1 ^ (fixed >> i & 1)))
        cols = []
        for j in range(bits):
            v = 1 << j
            image = field_mul(v, field_mul(v, v))
            for i in range(j):
                if fixed >> i & 1:
                    u = 1 << i
                    image ^= field_mul(u, field_mul(v, v)) ^ field_mul(v, field_mul(u, u))
            cols.append(v | (image << bits))
        rows = [sum(((u >> j) & 1) << i for i, u in enumerate(cols)) for j in range(2*bits)]
        yield poly, rows
