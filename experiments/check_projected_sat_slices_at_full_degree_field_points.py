"""Independent literal test for the all-surviving-slices interpolation rule.

Import only the signed input clauses. Reconstruct assignments, local events,
third moments, Frobenius orbits and the rank certificate from scratch.
"""
from collections import Counter
from functools import cache, reduce
from itertools import combinations, product
from operator import xor

import numpy as np
import z3

from normalized_cubic_slices_on_a_signed_three_sat_input import Program


def dot(u, v):
    return (u & v).bit_count() & 1


def bits(u):
    while u:
        i = (u & -u).bit_length() - 1
        yield i
        u ^= 1 << i


def basis(rows):
    pivots = {}
    for v in rows:
        while v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return tuple(pivots.values())


def satisfied(row, w):
    return any(w[abs(j)] == (j > 0) for j in row)


def compatible(p, q):
    return all(p[i] == q[i] for i in p.keys() & q.keys())


class Labels:
    def __init__(self, rows):
        self.rows = rows
        names = sorted({abs(j) for row in rows for j in row})
        x = {i: z3.Bool(f'x{i}') for i in names}
        solver = z3.Solver()
        for row in rows:
            assert len(set(map(abs, row))) == 3
            solver.add(z3.Or(*(x[abs(j)] == (j > 0) for j in row)))
        assert solver.check() == z3.sat
        w = {i: int(z3.is_true(solver.model()[v])) for i, v in x.items()}
        assert all(satisfied(row, w) for row in rows)
        solver.add(z3.Or(*(x[i] != bool(w[i]) for i in names)))
        assert solver.check() == z3.unsat
        self.word = w
        self.groups, records = [], []
        for name in names:
            self.groups.append(3 << len(records))
            records.extend(({name: 0}, {name: 1}))
        for row in rows:
            self.groups.append(127 << len(records))
            for values in product(range(2), repeat=3):
                r = dict(zip(sorted(map(abs, row)), values))
                if satisfied(row, r):
                    records.append(r)
        self.records = records
        self.n = len(records)
        self.truth = sum(1 << j for j, r in enumerate(records) if r.items() <= w.items())
        assert self.truth.bit_count() == len(self.groups)
        self.bad = [sum(1 << j for j, t in enumerate(records) if not compatible(s, t))
                    for s in records]


def contexts(rows, marker):
    """Infer symbol scopes by signed clause patterns, without placement advice."""
    known = set(rows)
    groups = sorted(r for r in known if min(r) > 0 and
                    all((-i, -j, 3) in known for i, j in combinations(r, 2)))
    symbol = {v: g for g, group in enumerate(groups) for v in group}
    assert len(groups) == 7 and len(symbol) == 21
    triples = Counter(frozenset(symbol[-j] for j in row)
                      for row in rows if all(-j in symbol for j in row))
    scopes = sorted((t for t, count in triples.items() if count == 18), key=sorted)
    pair = {i for i in range(7) if sum(i in t for t in scopes) == 1}
    assert len(scopes) == 4 and len(pair) == 2
    bags = []
    for scope in scopes:
        ids = sorted(scope | pair if scope & pair else scope)
        states = []
        for active in product(*(groups[i] for i in ids)):
            w = {1: 1, 2: marker, 3: 0, 4: 0, 5: 0}
            w.update({j: int(j in active) for i in ids for j in groups[i]})
            if all(satisfied(row, w) for row in rows if all(abs(i) in w for i in row)):
                states.append(w)
        assert len(states) == 9
        bags.append(states)
    for size in range(5):
        for subset in combinations(range(4), size):
            choices = [c for c in product(*(bags[j] for j in subset))
                       if all(compatible(u, v) for u, v in combinations(c, 2))]
            assert len(choices) == (1, 9, 27, 27, 0)[size]
            if size < 3:
                for j in set(range(4)) - set(subset):
                    for c in choices:
                        assert sum(all(compatible(u, v) for u in c) for v in bags[j]) == 3**(2-size)
    return bags


def columns(labels, tag):
    bags = contexts(labels.rows, tag)
    events, witnesses = [], [0]*36
    for j, record in enumerate(labels.records):
        bag = max(i for i, b in enumerate(bags) if record.keys() <= b[0].keys())
        event = tuple(9*bag+i for i, w in enumerate(bags[bag]) if record.items() <= w.items())
        events.append(event)
        for i in event:
            witnesses[i] |= 1 << j
    states = sum(bags, [])
    table = [[0]*36 for _ in states]
    for i, j, k in product(range(36), repeat=3):
        if (compatible(states[i], states[j]) and compatible(states[j], states[k])
                and compatible(states[k], states[i])):
            table[i][j] ^= witnesses[k]

    @cache
    def extend(left, right):
        return reduce(xor, (table[i][j] for i in left for j in right), 0)

    return [[extend(s, t) for t in events] for s in events]


def verify(labels, cube, h, vanished):
    """All ordered pair fibers, including simultaneous zero predicates."""
    n = labels.n

    @cache
    def mass(column):
        parities = {dot(column, group) for group in labels.groups}
        assert len(parities) == 1
        return parities.pop()

    diagonal = sum(1 << i for i, r in enumerate(h) if r >> i & 1)
    assert all(dot(diagonal, g) for g in labels.groups)
    width = (n+7)//8
    for i, row in enumerate(cube):
        packed = b''.join(col.to_bytes(width, 'little') for col in row)
        matrix = np.unpackbits(np.frombuffer(packed, dtype=np.uint8).reshape(n, width),
                               axis=1, bitorder='little')[:, :n]
        assert np.array_equal(matrix, matrix.T)
        assert row[i] == h[i] and mass(h[i]) == (h[i] >> i & 1)
        for j, col in enumerate(row):
            assert cube[j][i] == col and mass(col) == (h[i] >> j & 1)
            assert not (col and (labels.bad[i] >> j & 1))
            assert not col & (labels.bad[i] | labels.bad[j])
            assert not dot(col, vanished)


def repaired(labels, cube, h, x):
    u = 12  # two records of variable 2
    assert dot(u, x) and dot(labels.truth, x)
    assert not any(dot(s, x) for s in h)
    matrix = [sum(dot(col, x) << j for j, col in enumerate(row)) for row in cube]
    assert any(matrix)
    for i, row in enumerate(matrix):
        assert not (row >> i & 1) and not dot(row, x)
        assert not any(dot(row, group) for group in labels.groups)
        if 2 in labels.records[i]:
            assert not row
    changed = [[col ^ (u if matrix[i] >> j & 1 else 0)
                ^ (matrix[j] if u >> i & 1 else 0)
                ^ (matrix[i] if u >> j & 1 else 0)
                for j, col in enumerate(row)] for i, row in enumerate(cube)]
    verify(labels, changed, h, x)
    return len(basis(matrix)), sum(c.bit_count() for row in changed for c in row)


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


class Encoder:
    """Represent every field point by the least element of its squaring orbit."""
    def __init__(self, length):
        q = 4
        while q < 64*length:
            q *= 4
        t = q.bit_length()-1
        mod = next(m for m in range(q+1, 2*q, 2)
                   if all(remainder(m, g) for g in range(2, 2 << (t//2))))
        all_z = np.arange(q, dtype=np.uint32)
        sq = np.zeros_like(all_z)
        for i in range(t):
            sq ^= ((all_z >> i) & 1)*remainder(1 << (2*i), mod)
        x = low = all_z
        for _ in range(t):
            x = sq[x]
            low = np.minimum(low, x)
        assert (x == all_z).all()
        z, sizes = np.unique(low, return_counts=True)
        powers = np.empty((length, len(z)), dtype=np.uint32)
        powers[0] = 1
        for i in range(1, length):
            v, w = np.zeros_like(z), powers[i-1]
            for j in range(t):
                v ^= ((z >> j) & 1)*w
                w = (w << 1) ^ ((w >> (t-1))*mod)
            powers[i] = v
        self.t, self.q, self.z, self.sizes, self.powers = t, q, z, sizes, powers
        print('Length, Q, modulus, orbits', length, q, mod, len(z))

    def at(self, point, form):
        i = list(self.z).index(point)
        assert self.sizes[i] == self.t
        return sum(dot(int(w), form) << j for j, w in enumerate(self.powers[:, i]))

    def evaluate(self, vector):
        return np.bitwise_xor.reduce(self.powers[list(bits(vector))], axis=0)

    def count(self, span, target):
        """Number of addresses vanishing on span but odd on target, grouped by degree."""
        evaluations = np.stack([self.evaluate(w) for w in (*span, target)]).T
        counts = Counter()
        for size, vals in zip(self.sizes, evaluations):
            u = basis(map(int, vals[:-1]))
            if len(basis(u + (int(vals[-1]),))) > len(u):
                counts[int(size)] += int(size) << (self.t - len(u) - 1)
        return dict(counts)

    def hyperplane(self, a):
        values = self.evaluate(a)
        weight = self.q//2 * int(self.sizes[values != 0].sum())
        v = ()
        for i, size in enumerate(self.sizes):
            if size != self.t:
                continue
            r = int(values[i])
            masks = []
            for bit in range(self.t):
                form = (1 << bit) ^ ((r & -r) if (r >> bit & 1) else 0)
                packed = np.packbits([dot(int(t), form) for t in self.powers[:, i]],
                                     bitorder='little')
                masks.append(int.from_bytes(packed, 'little'))
            v = basis(v + tuple(masks))
            if len(v) == len(self.powers)-1:
                break
        assert len(v) == len(self.powers)-1 and all(not dot(a, x) for x in v)
        return weight, v


def unique_control():
    desired = (0, 1, 0, 1, 1)
    rows = []
    for scope in ((1, 2, 3), (3, 4, 5)):
        for v in product(range(2), repeat=3):
            if v != tuple(desired[i-1] for i in scope):
                rows.append(tuple(-i if b else i for i, b in zip(scope, v)))
    labels = Labels(tuple(rows))
    # A missing compatible record in any block kills the whole pair row.
    active = (1 << labels.n)-1
    for _ in range(2):
        active = sum(1 << i for i in bits(active)
                     if all(active & g & ~labels.bad[i] for g in labels.groups))
    assert active == labels.truth  # second pass kills the diagonal
    field = Encoder(labels.n)
    weight, vanishing = field.hyperplane(active)
    assert len(vanishing) == 107 and 8*weight**3 == field.q**6
    # A true representative plus a nonzero alternating direction on three
    # variable blocks. The direction survives even on a unique formula.
    blocks = labels.groups[:3]
    extra = [[0]*labels.n for _ in labels.records]
    for i, j in product(range(6), repeat=2):
        if i//2 != j//2:
            extra[i][j] = blocks[3-i//2-j//2]
    rep = [[col ^ (active if active >> i & active >> j & 1 else 0)
            for j, col in enumerate(row)] for i, row in enumerate(extra)]
    verify(labels, rep, [row[i] for i, row in enumerate(rep)], 0)
    for v in vanishing:
        assert all(not dot(c ^ d, v) for row, alt in zip(rep, extra) for c, d in zip(row, alt))
    assert any(dot(v, blocks[0]) for v in vanishing)
    print('Shared-variable control rank, L, weight, cube weight', len(vanishing), labels.n,
          weight, weight**3)


EXCHANGES = ((110, 86), (0, 43), (42, 70), (5, 93), (48, 21), (90, 57), (92, 54),
             (20, 99), (30, 6), (114, 75), (8, 49), (26, 28), (50, 35), (111, 102),
             (52, 7), (100, 62), (118, 58), (38, 71), (109, 68), (83, 12))


def signed_examples():
    field = Encoder(899)
    x = field.at(137, 2280)
    other = field.at(2, 1)
    simultaneous = []
    for forced in (0, 1):
        rows = list(Program(forced).rows)
        for reorder in (False, True):
            if reorder:
                for i, j in EXCHANGES:
                    rows[i], rows[j] = rows[j], rows[i]
            labels = Labels(tuple(rows))
            a = labels.truth
            assert labels.n == 899 and len(rows) == 121 and labels.word[2] == forced
            weight, good = field.hyperplane(a)
            test = other if reorder else x
            assert dot(a, test) and len(basis(good+(test,))) == labels.n
            assert weight == (2146959360 if reorder and forced else 2**31)
            print('Sign, reordered, true scalar weight, hyperplane rank', forced, reorder,
                  weight, len(good))
            for tag in (0, 1):
                c = columns(labels, tag)
                h = [r[i] for i, r in enumerate(c)]
                verify(labels, c, h, 1)
                assert (h[3] >> 3 & 1, h[2] >> 2 & 1) == (tag, 1-tag)
                full = basis(col for row in c for col in row)
                pair = basis(h)
                assert (len(full), len(pair)) == (33, 21)
                direct = field.count(full, a)
                if reorder:
                    assert not any(dot(v, other) for v in full)
                    assert direct == {1: 32768, 16: 16}
                    print('  Retained direct hits by degree', tag, direct)
                    continue
                assert direct == {1: 32768}
                correction = repaired(labels, c, h, x)
                assert correction == (24, 46376249)
                constraints = basis(pair + (a ^ 12,))
                count = field.count(constraints, a)
                assert count == {16: ((720, 656), (704, 608))[forced][tag]}
                simultaneous.extend(constraints)
                print('  Tag, uncorrected, corrected hits, matrix rank and updated weight',
                      tag, direct, count, correction)
    together = field.count(basis(simultaneous), 12)
    assert together == {16: 256}
    print('All four corrected signs at once', together)


if __name__ == '__main__':
    unique_control()
    signed_examples()
