"""Read the genuine address by eliminating coupled local choices.

Only the generating side receives the tables. No planted word, affirmative
pivot promise, or address score is supplied to choose(). The restricted
family has small check rank minus the number of nonsingleton tables.
"""
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import chain, product
from operator import xor
from random import Random
from unittest.mock import patch

from lifting_a_hidden_flat_in_the_address_sign_test import (
    dot, linear, solve, span, support,
)
from pricing_a_genuine_address_by_public_quadratic_derivatives import (
    address, extend, late, source,
)


def total(xs):
    return reduce(xor, xs, 0)


def summands(size):
    assert size >= 2
    return [1] * (size - 3) + [1, 2, 3] if size % 2 else [1] * size


class Series:
    """Ordinary field power series through degree k, low degree first."""

    def __init__(self, b, k):
        assert k >= 0
        self.k = k
        self.one = [1] + [0]*k
        self.zero = [0]*(k+1)
        self.field = late.Alphabet(max(2, (2*b+1).bit_length()))
        self.times = self.field.mul

    @staticmethod
    def add(x, y):
        return [a ^ b for a, b in zip(x, y)]

    def scale(self, x, a):
        return [self.times(a, v) for v in x]

    def mul(self, x, y):
        s = self.zero[:]
        for i, a in enumerate(x):
            if a:
                for j in range(self.k+1-i):
                    if y[j]:
                        s[i+j] ^= self.times(a, y[j])
        return s

    def inv(self, x):
        assert x[0]
        c = self.field.inverse[x[0]]
        y = [c]
        for i in range(1, self.k+1):
            y.append(self.times(c, total(self.times(x[j], y[i-j])
                                         for j in range(1, i+1))))
        return y

    def det(self, rows):
        out = self.one
        for i in range(len(rows)):
            j = next(j for j in range(i, len(rows)) if rows[j][i][0])
            rows[i], rows[j] = rows[j], rows[i]
            p = rows[i][i]
            out = self.mul(out, p)
            inv = self.inv(p)
            for row in rows[i+1:]:
                s = self.mul(row[i], inv)
                for h in range(i+1, len(rows)):
                    row[h] = self.add(row[h], self.mul(rows[i][h], s))
        return out

    def matrix_inverse(self, table, weights, gamma):
        b = len(table)
        rows = []
        for i, (options, w) in enumerate(zip(table, weights)):
            row = [total(a for x, a in zip(options, w) if (x >> j) & 1)
                   for j in range(b)]
            row[i] ^= gamma
            rows.append(row + [int(i == j) for j in range(b)])
        for i in range(b):
            j = next((j for j in range(i, b) if rows[j][i]), None)
            if j is None:
                return None
            rows[i], rows[j] = rows[j], rows[i]
            rows[i] = self.scale(rows[i], self.field.inverse[rows[i][i]])
            for j in range(b):
                if j != i and rows[j][i]:
                    rows[j] = self.add(rows[j], self.scale(rows[i], rows[j][i]))
        return [row[b:] for row in rows]

    def pivot(self, table, weights, target, gamma, matrix, subset):
        b = len(table)
        x = [self.zero[:] for _ in range(b+self.k)]
        for j in support(subset):
            x[b+j][1] = 1

        def term(label):
            answer = self.one
            for j in support(label):
                answer = self.mul(answer, self.add(self.one, x[j]))
            return answer

        for d in range(1, self.k+1):
            errors = [total(self.times(a, term(v)[d]) for v, a in zip(row, w))
                      for row, w in zip(table, weights)]
            # x[i][d] is still zero, including in the regularizing term.
            for i, row in enumerate(matrix):
                x[i][d] = total(self.times(a, y) for a, y in zip(row, errors))

        jac = []
        for i, (options, w) in enumerate(zip(table, weights)):
            row = [self.zero[:] for _ in range(b)]
            for v, a in zip(options, w):
                f = self.scale(term(v), a)
                for j in support(v & ((1 << b) - 1)):
                    row[j] = self.add(row[j], f)
            for j in range(b):
                row[j] = self.mul(row[j], self.inv(self.add(self.one, x[j])))
            row[i][0] ^= gamma
            jac.append(row)
        complement = ((1 << len(x)) - 1) ^ target
        return self.mul(self.det(jac), term(complement))[self.k]

    def score(self, table, weights, target):
        assert all(not total(w) for w in weights)
        b = len(table)
        samples = []
        for g in range(2*b+2):
            matrix = self.matrix_inverse(table, weights, g)
            if matrix is None:
                continue
            y = total(self.pivot(table, weights, target, g, matrix, subset)
                      for subset in range(1 << self.k))
            if not g:
                return y
            samples.append((g, y))
            if len(samples) > b:
                break
        assert len(samples) == b+1
        answer = 0
        for g, y in samples:
            for h, _ in samples:
                if g != h:
                    y = self.times(self.times(y, h), self.field.inverse[g ^ h])
            answer ^= y
        return answer


def choose(table, r, target):
    """Unique case. Verify every result, decline on an inconsistent profile."""
    b = len(table)
    if r < b:
        return None
    s = Series(b, r-b)
    w = [summands(len(row)) for row in table]
    value = s.score(table, w, target)
    if not value:
        return None
    answer, dyads = [0]*b, []
    remaining = target
    for i, row in enumerate(table):
        if len(row) == 2:
            dyads.append(i)
        else:
            diff = []
            for j in range(len(row)-1):
                w[i][j] ^= 1
                w[i][-1] ^= 1
                if s.score(table, w, target) ^ value:
                    diff.append(j)
                w[i][j] ^= 1
                w[i][-1] ^= 1
            if len(diff) not in (1, len(row)-1):
                return None
            answer[i] = diff[0] if len(diff) == 1 else len(row)-1
        remaining ^= row[answer[i]]
    basis = [table[i][0] ^ table[i][1] for i in dyads]
    rows = [(sum(((u >> j) & 1) << i for i, u in enumerate(basis)),
             (remaining >> j) & 1) for j in range(r)]
    try:
        bits, _ = solve(len(dyads), rows)
    except ValueError:
        return None
    for h in support(bits):
        answer[dyads[h]] = 1
    assert target == total(row[j] for row, j in zip(table, answer))
    return answer

def crosscheck():
    rng = Random(241)
    checks = Counter()
    for b, k, _ in product(range(1, 5), range(4), range(8)):
        ring = Series(b, k)
        r = b + k
        table = [[rng.randrange(1 << r) for _ in range(rng.randrange(2, 6))]
                 for _ in range(b)]
        weights = [[rng.randrange(ring.field.q) for _ in row[:-1]] for row in table]
        for w in weights:
            w.append(total(w))
        index = [range(len(row)) for row in table]
        target = (rng.randrange(1 << r) if rng.getrandbits(1)
                  else total(rng.choice(row) for row in table))
        mask, hits = 0, []
        for ids in product(*index):
            if total(row[i] for row, i in zip(table, ids)) == target:
                hits.append(ids)
                term = 1
                for w, i in zip(weights, ids):
                    term = ring.times(term, w[i])
                mask ^= term
        assert ring.score(table, weights, target) == mask
        found = choose(table, r, target)
        if found is not None:
            assert tuple(found) in hits
        if len(hits) == 1:
            assert found == list(hits[0])
        checks[min(len(hits), 2), ring.matrix_inverse(table, weights, 0) is None] += 1
    two = [[0, 1, 2, 3], [0, 4, 8, 12]]
    assert Series(2, 2).matrix_inverse(two, [[1]*4]*2, 0) is None
    assert all(choose(two, 4, j) == [j % 4, j//4] for j in range(16))
    print("min(2,count), singular", sorted(checks.items()), "plus 16", flush=True)


def instance():
    # Each local span has dimension three even after hiding the solution.
    original = [[0, 1, 255, 53], [0, 2, 740, 166], [0, 4, 473, 132],
                [0, 8, 200, 122], [0, 16, 246, 592], [0, 32, 1204, 1220],
                [0, 64, 657, 514], [0, 128, 469, 1124]]
    r = 11
    rng = Random(119)
    basis = span([rng.getrandbits(r) for _ in range(35)])
    assert len(basis) == r
    target = 0
    table = []
    for row in original:
        offset = rng.getrandbits(r)
        target ^= offset
        options = [linear(basis, v) ^ offset for v in row]
        rng.shuffle(options)
        table.append(options)
    diffs = [[v ^ opts[0] for v in opts[1:]] for opts in table]
    for i, directions in enumerate(diffs):
        assert len(span(directions)) == 3
        assert len(span(chain.from_iterable(diffs[:i] + diffs[i+1:]))) == r
    return table, r, target


def compile_tables(table, r, target):
    # Two private bits and their product give each four-way lookup.
    n = 2*len(table)
    ops = [("and", j, j+1) for j in range(0, n, 2)]
    columns = [0]*(n+len(table))
    for i, (a, b, c, d) in enumerate(table):
        target ^= a
        columns[2*i:2*i+2] = [a ^ b, a ^ c]
        columns[n+i] = a ^ b ^ c ^ d
    pins = []
    for j in range(r):
        u, *others = [i for i, v in enumerate(columns) if v & (1 << j)]
        for v in others:
            ops.append(("xor", u, v))
            u = n+len(ops)-1
        pins.append((u, (target >> j) & 1))
    return n, ops, pins


def signed():
    table, r, target = instance()
    n, ops, pins = compile_tables(table, r, target)
    size_old = n + len(ops)
    rng = Random(587)
    masks = [[rng.getrandbits(size_old+1) for _ in range(5)] for _ in range(5)]
    chosen = choose(table, r, target)
    payload = sum(a << (2*i) for i, a in enumerate(chosen))
    old = extend(payload, n, ops)
    prediction = address(old, [linear(group, 31) for group in masks])

    # Separate check by a direct walk through the old circuit.
    hits = []
    for word in range(1 << n):
        lifted = extend(word, n, ops)
        if all(((lifted >> i) & 1) == b for i, b in pins):
            hits.append(lifted)
    assert hits == [old]
    pad = 1 << (250+26*size_old).bit_length()
    generated = source(n, hits[0], ops, pins, masks, pad)
    assert size_old < 300 and generated[-1] <= pad
    print("options", chosen, "payload", payload, "old", size_old, "pad", pad,
          "predicted", prediction, flush=True)
    with patch.object(late, "PAD", pad):
        f, true = next(p for seed in range(400, 500)
                       if (p := late.circuit(seed, source=lambda: generated)))
    size, clauses = f.full()
    perm, printed = late.rename(size, clauses, Random(910))
    del clauses
    x, y = [late.relabel(w, perm) for w in f.pair(true)]
    assert late.satisfied(printed, x, y)
    changes = [late.chord(late.high(late.H, root)) for root in late.X]
    loops = [abs(perm[f.tags[i, i]]) for i in range(8)]
    true_diff = late.packed(x ^ y, loops)
    goal = changes[prediction & 7]
    assert prediction == generated[2] and true_diff == goal
    menu = [a for a in range(256) if dot(a, goal)]
    assert len(menu) == 128

    def score(word):
        return Fraction(sum(dot(a, word) for a in menu), len(menu))

    matched = sum(score(changes[z & 7]) for z in range(32))/32
    assert score(true_diff) == 1 and matched == Fraction(9, 16)
    print("names", size, "printed", len(printed), "mask mean", score(true_diff),
          "matched", matched, "address", prediction)


if __name__ == "__main__":
    crosscheck()
    signed()
