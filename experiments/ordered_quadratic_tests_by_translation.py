"""Simultaneous quadratic tests above known single affine guards.

Each test is (constant, linear_mask, edges), interpreted as the XOR of
these three parts, required to be 1. Edges are pairs of distinct indices.
Repeated edges cancel. Intersections between tests are allowed.
"""

from functools import lru_cache
from secrets import randbits

from one_guard_readouts_by_binary_group_products import Algebra, bits, truth


def alternating_pairs(polar):
    """Express a symmetric zero-diagonal matrix as paired outer products."""
    a = polar.copy()
    while any(a):
        i = next(i for i, row in enumerate(a) if row)
        j = next(bits(a[i]))
        u, v = a[i], a[j]
        for t in bits(u):
            a[t] ^= v
        for t in bits(v):
            a[t] ^= u
        assert not (a[i] or a[j])
        yield u, v


class Block:
    """Basis order is mass, polar coordinates in adjacent pairs, test minus offset."""
    def __init__(self, n, test):
        constant, linear, edges = test
        if constant not in (0, 1) or not 0 <= linear < 1 << n:
            raise ValueError('bad constant or linear row')
        polar = [0]*n
        for i, j in edges:
            if not (0 <= i < n and 0 <= j < n and i != j):
                raise ValueError('reduce each square to a linear term')
            polar[i] ^= 1 << j
            polar[j] ^= 1 << i
        self.constant, self.linear = constant, linear
        self.polar = polar
        self.forms = [m for pair in alternating_pairs(polar) for m in pair]
        self.last = len(self.forms)+1
        self.dim = self.last+1

    def signed(self, x):
        result = (self.linear & x).bit_count()
        for i in bits(x):
            result ^= (self.polar[i] & x & ((1 << i)-1)).bit_count()
        return (result & 1) ^ self.constant

    def image(self, x):
        yield 0
        for j, m in enumerate(self.forms, 1):
            if (m & x).bit_count() & 1:
                yield j
        if self.signed(x) ^ self.constant:
            yield self.last

    def product(self, i, j):
        if not (i and j):
            return i+j
        if i != self.last and ((i-1) ^ 1) == j-1:
            return self.last
        return -1


class Translation:
    """Sparse multiplication in the tensor product of the response algebras."""
    def __init__(self, n, tests, degree):
        self.blocks = [Block(n, test) for test in tests]
        self.field = Algebra(0, degree)
        self.dim = 1
        for block in self.blocks:
            self.dim *= block.dim
        self.one = {0: 1}

        @lru_cache(maxsize=65536)
        def product(i, j):
            out, stride = 0, 1
            for b in self.blocks:
                i, li = divmod(i, b.dim)
                j, lj = divmod(j, b.dim)
                t = b.product(li, lj)
                if t < 0:
                    return -1
                out += stride*t
                stride *= b.dim
            return out
        self.index = product

        @lru_cache(maxsize=65536)
        def selected(i):
            for b in self.blocks:
                i, j = divmod(i, b.dim)
                if j != b.last and (j or not b.constant):
                    return False
            return True
        self.selected = selected

    def delta(self, x):
        out = {0: 1}
        for b in reversed(self.blocks):
            out = {b.dim*i+j: 1 for j in b.image(x) for i in out}
        return out

    def product(self, a, b):
        out = {}
        for i, x in a.items():
            for j, y in b.items():
                t = self.index(i, j)
                if t >= 0:
                    out[t] = out.get(t, 0) ^ self.field.mul(x, y)
        return {i: x for i, x in out.items() if x}

    def control(self, a, z):
        out = {i: self.field.mul(x, z) for i, x in a.items()}
        out[0] ^= 1 ^ z
        assert out[0] == 1
        return {i: x for i, x in out.items() if x}

    def response(self, a):
        value = 0
        for i, x in a.items():
            if self.selected(i):
                value ^= x
        return value


class Evaluation:
    def __init__(self, guards, tests, activities, degree):
        n = len(guards)
        if len(activities) != n or any(not 0 <= v < 1 << degree for v in activities):
            raise ValueError('bad activities')
        self.guards = guards
        uses = [[] for _ in guards]
        for i, (m, b) in enumerate(guards):
            if not (0 <= m < 1 << n and not m % (2 << i) and b in (0, 1)):
                raise ValueError('unordered guard')
            for j in bits(m):
                uses[j].append(i)
        self.ring = ring = Translation(n, tests, degree)
        self.out = ring.one
        self.enabled, self.unit = [], []
        for i, (_, permission) in enumerate(guards):
            value = ring.delta(1 << i)
            for j in uses[i]:
                value = ring.product(value, self.unit[j])
            self.enabled.append(value)
            self.unit.append(ring.control(value, activities[i]))
            if permission:
                self.out = ring.product(self.out, self.unit[i])

    def witness(self):
        state, x, r = self.out, 0, self.ring
        if not r.response(state):
            return None
        for i in reversed(range(len(self.guards))):
            if truth(self.guards[i], x):
                state = r.product(state, self.unit[i])
                if not r.response(state):
                    x |= 1 << i
                    state = r.product(state, self.enabled[i])
                assert r.response(state)
        assert state == r.delta(x) and all(b.signed(x) for b in r.blocks)
        assert all(truth(self.guards[i], x) for i in bits(x))
        return x


def find(guards, tests, draw=randbits):
    degree = max(1, (4*len(guards)-1).bit_length())
    return Evaluation(guards, tests, [draw(degree) for _ in guards], degree).witness()
