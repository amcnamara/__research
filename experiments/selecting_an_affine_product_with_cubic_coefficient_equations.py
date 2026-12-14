"""Find products in affine coefficient sections by cubic Boolean closure.

Rows are sets of squarefree monomials specified by variable masks. A pin
(mask,bit) prescribes the parity of the named row coefficients. Complete
on an affine-hidden ordered one-guard presentation plus one arbitrary
quadratic. A positive returned product is always checked.
"""
from functools import reduce
from itertools import combinations
from operator import xor


def cells(n):
    return [sum(1 << i for i in s) for d in range(4) for s in combinations(range(n), d)]


def ones(word):
    while word:
        bit = word & -word
        yield bit.bit_length()-1
        word ^= bit


def span(rows):
    b = {}
    for v in rows:
        while v and v.bit_length() in b:
            v ^= b[v.bit_length()]
        if v:
            b[v.bit_length()] = v
    return list(b.values())


def factors(f):
    if all(t.bit_count() <= 1 for t in f):
        return f, {0}
    # A polar-one pair at the two ends of a quadratic monomial.
    i, j = ones(next(t for t in f if t.bit_count() == 2))
    a = {t ^ (1 << i) for t in f if (t >> i) & 1}
    b = {t ^ (1 << j) for t in f if (t >> j) & 1}
    result = set()
    for u in a:
        for v in b:
            result ^= {u | v}
    if result == f:
        return a, b


class ProductSections:
    def __init__(self, n, rows):
        self.F = tuple(map(set, rows))
        if n < 0 or any(t < 0 or t >> n or t.bit_count() > 2 for f in self.F for t in f):
            raise ValueError("expected quadratic rows")
        self.m = len(self.F)
        W = cells(self.m)
        self.one = (1 << len(W))-1
        self.coord = [sum(((w >> i) & 1) << j for j, w in enumerate(W)) for i in range(self.m)]
        # Evaluations on selectors of weight at most three. Third
        # differences at the origin test membership at degree two.
        pos = {w: i for i, w in enumerate(W)}
        self.cubes = []
        for a in W:
            if a.bit_count() == 3:
                i, j, k = [1 << h for h in ones(a)]
                self.cubes.append(sum(1 << pos[v] for v in (0, i, j, k, i | j, i | k, j | k, a)))
        # Transpose the given system so each x gives one linear function.
        pieces = {}
        for f, c in zip(self.F, self.coord):
            for term in f:
                pieces[term] = pieces.get(term, 0) ^ c

        def value(x):
            return reduce(xor, (v for t, v in pieces.items() if t & x == t), 0)
        sites = cells(n)
        values = {x: value(x) for x in sites}

        def cubic_tests():
            for s in sites[1:]:
                shifted = [value(x ^ s) for x in sites]
                beta = span(values[0] ^ values[s] ^ values[x] ^ shifted[i+1]
                            for i, x in enumerate(sites[1:n+1]))
                if beta:
                    pairs = span(values[x] & y for x, y in zip(sites, shifted))
                    for b in beta:
                        for p in pairs:
                            yield b & p
        self.full = self._grow(({}, {}), cubic_tests())

    def _grow(self, frame, extra):
        high, low = (d.copy() for d in frame)
        for row in extra:
            todo = [row]
            while todo:
                v = todo.pop()
                if not v:
                    continue
                test = sum(((v & cube).bit_count() % 2) << i for i, cube in enumerate(self.cubes))
                while test and test.bit_length() in high:
                    a, b = high[test.bit_length()]
                    test ^= a
                    v ^= b
                if test:
                    high[test.bit_length()] = test, v
                    continue
                while v and v.bit_length() in low:
                    v ^= low[v.bit_length()]
                if v:
                    low[v.bit_length()] = v
                    todo.extend(v & x for x in self.coord)
        v = self.one
        while v and v.bit_length() in low:
            v ^= low[v.bit_length()]
        if v:
            return high, low

    def _pin(self, mask, bit):
        if mask < 0 or mask >> self.m or bit not in (0, 1):
            raise ValueError("invalid pin")
        return reduce(xor, (self.coord[i] for i in ones(mask)), self.one if bit else 0)

    def feasible(self, pins=()):
        return self._grow(self.full, (self._pin(*p) for p in pins)) is not None

    def find(self, pins=()):
        pins = tuple(pins)
        frame = self._grow(self.full, (self._pin(*p) for p in pins))
        word = 0
        for i, c in enumerate(self.coord):
            if frame is None:
                return
            child = self._grow(frame, [c])
            if child is None:
                child = self._grow(frame, [c ^ self.one])
                word |= 1 << i
            frame = child
        if frame is not None:
            assert all((mask & word).bit_count() % 2 == v for mask, v in pins)
            pair = factors(reduce(xor, (self.F[i] for i in ones(word)), set()))
            if pair is not None:
                return word, pair
