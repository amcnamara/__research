"""Exact tests for the two-guard degree bound and the coloring pullback."""

from itertools import combinations_with_replacement
from random import Random
from two_affine_guards_and_a_single_readout import (
    profile, span, legal, indices, solve, stack, coloring)
from readout_frontier import guard, basis_insert, moments


def ordinary(rows, cap, target=None):
    """All power monomials through cap. Close under dynamic multiplication."""
    n = len(rows)
    powers = [t for d in range(cap+1) for t in combinations_with_replacement(range(n), d)]
    index = {t: j for j, t in enumerate(powers)}
    bit = lambda t: 1 << index[t]
    basis = {}
    for i, tests in enumerate(rows):
        basis_insert(basis, bit((i,)) + bit((i, i)))
        for m, c in tests:
            basis_insert(basis, (1-c)*bit((i,)) + sum(bit((i, j)) for j in indices(m)))
    if target:
        m, c = target
        basis_insert(basis, (1-c) + sum(bit((i,)) for i in indices(m)))
    before = -1
    cutoff = next(j for j, m in enumerate(powers) if len(m) == cap)
    maps = [[bit(tuple(sorted(m+(i,)))) for m in powers[:cutoff]] for i in range(n)]
    while len(basis) != before:
        before = len(basis)
        lower = [val for j, val in basis.items() if j < cutoff]
        for row in lower:
            terms = list(indices(row))
            for lift in maps:
                basis_insert(basis, sum(lift[j] for j in terms))
    return bit, basis


def random_rows(random, n):
    rows = []
    for i in range(n):
        limit = 1 << (n-i-1)
        terms = random.sample(range(1, limit), min(limit-1, random.randrange(1, 3)))
        rows.append([(a << (i+1), random.getrandbits(1)) for a in terms])
    return rows


def check_spans():
    rand = Random(998243)
    count = 0
    for n in range(3, 7):
        for _ in range(12):
            rows = random_rows(rand, n)
            words = [x for x in range(1 << n) if legal(x, rows)]
            for budget in (1, 2, 3):
                cols, witnesses = span(rows, budget)
                actual = {}
                for x in witnesses:
                    assert legal(x, rows) and basis_insert(actual, moments(x, cols))
                assert not any(basis_insert(actual, moments(x, cols)) for x in words)
                bit, pc = ordinary(rows, budget+1)
                visible = sum(bit(tuple(indices(m))) for m in cols)
                projected = {}
                for row in pc.values():
                    basis_insert(projected, row & ~visible)
                assert len(pc)-len(projected) == len(cols)-len(actual)
                count += 1
            m = rand.randrange(1, 1 << n)
            for target in ((m, 0), (m, 1)):
                x = solve(rows, target)
                assert (x is None) == (not any(guard(y, target) for y in words))
                assert x is None or x in words and guard(x, target)
    print('weighted scopes, actual spans and ordinary proof spaces', count)


def check_jump():
    rows = [[(50, 0), (110, 1)], [(96, 1)], [(80, 0)], [(16, 0)], [(32, 0)], [(64, 1)], []]
    assert profile(rows)[0] == (2, 1, 1, 1, 1, 1, 1)
    assert solve(rows, (1, 0)) is None
    counts = []
    for cap in (2, 3):
        _, proof = ordinary(rows, cap, (1, 0))
        counts.append((len(proof), 0 in proof))
    assert [success for _, success in counts] == [False, True]
    hits = [solve([[t]] + rows[1:], (1, 0)) for t in rows[0]]
    assert None not in hits
    print('two guards at root only, ranks and refutation at 2/3', counts, 'one-guard hits', hits)
    for n in range(2, 9):
        rows, j = stack([[] for _ in range(n)], [(1 << i, 0) for i in range(n)])
        w, heights = profile(rows)
        assert (j, w[0], heights[0]) == (n-1, n, (n-1).bit_length())
        truncated = list(range((1 << n)-1))
        low = {}
        assert all(basis_insert(low, moments(x, truncated)) for x in truncated)
        assert not basis_insert(low, moments((1 << n)-1, truncated))
        assert legal((1 << len(rows))-1, rows)
        for i in range(n):
            # Maximal propagation under this input with one missing leaf.
            x = ((1 << n)-1-(1 << i)) << j
            for b in reversed(range(j)):
                if all(guard(x, t) for t in rows[b]):
                    x |= 1 << b
            assert legal(x, rows) and not (x & 1)
    print('full conjunction detected only at top input moment through eight inputs')


def project(rows, image, n, bad):
    """Project every guarded and Boolean axiom as formal polynomials."""
    expected = {frozenset({tuple(sorted(pair))}) for pair in bad}
    expected.update(frozenset([(), (3*i,), (3*i+1,), (3*i+2,)]) for i in range(n))
    expected.update(frozenset({(i,), (i, i)}) for i in range(3*n))
    support = set()
    for i, tests in enumerate(rows):
        u = image[i]
        if u is not None:
            support.add(frozenset({(u,), (u, u)}))
        for m, c in tests:
            value = set()
            for v in [image[j] for j in indices(m)] + [None] * (1-c):
                term = tuple(sorted(t for t in (u, v) if t is not None))
                value.symmetric_difference_update([term])
            if value:
                support.add(frozenset(value))
    assert image[0] is None and expected == support
    return len(expected)


def check_colors():
    for n in (3, 4, 7, 9):
        edges = [(i, j) for i in range(n) for j in range(i+1, n)
                 if n != 9 or i // 3 != j // 3]
        for pad in (False, True):
            rows, image, bad = coloring(n, edges, pad)
            terms = project(rows, image, n, bad)
            w, h = profile(rows)
            assert all(not pad or len(r) in (0, 2) for r in rows)
            if n in (7, 9):
                assert len(rows) == (46 + 12*pad)*n - 1
                assert h[0] == (22*n-1).bit_length() + pad
            honest = []
            if n < 5:
                for z in range(1 << (3*n)):
                    y = sum(1 << i for i, u in enumerate(image) if u is None or z >> u & 1)
                    if legal(y, rows):
                        assert all(sum(z >> (3*i+c) & 1 for c in range(3)) == 1 for i in range(n))
                        assert not any((z >> a & 1) and (z >> b & 1) for a, b in bad)
                        honest.append(y)
                assert len(honest) == (6 if n == 3 else 0)
            if n == 9:
                z = sum(1 << (3*i + i//3) for i in range(n))
                y = sum(1 << i for i, u in enumerate(image) if u is None or z >> u & 1)
                assert y & 1 and legal(y, rows)
                honest.append(y)
            assert legal(0, rows)
            print('graph, padded, flags, projected axioms, depth, weight, tested hits',
                  n, pad, len(rows), terms, h[0], w[0], len(honest))


if __name__ == '__main__':
    check_spans()
    check_jump()
    check_colors()
