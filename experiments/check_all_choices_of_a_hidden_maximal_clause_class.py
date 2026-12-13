"""Exhaust every local branch of the signed maximal class reader at small sizes."""
from collections import Counter
from itertools import combinations, product
from one_hidden_word_without_visible_binary_equations import initial, change
from unittest.mock import patch
import pinning_maximal_classes_of_affinely_hidden_binary_clauses as p
from testing_the_prescribed_classes_of_hidden_binary_products import (
    attached, binary_system, first_seed)
from testing_public_signed_triples_without_a_complete_border import encode


def values(forms, x):
    return sum(((x & u).bit_count() & 1) << i for i, u in enumerate(forms))


def points(n, eqs):
    return {x for x in range(1 << n) if all(sum(x & m == m for m in row) % 2 == 0 for row in eqs)}


def branches(n, eqs, U):
    call = p.search
    seen = []

    def capture(*args):
        out = call(*args)
        seen.extend(out[0])
        return out
    with patch.object(p, 'search', capture):
        pick, size = p.local(n, eqs, U)
    if not size:
        assert not seen
        seen = list(range(1 << len(U)))
    assert seen[0] == pick and len(seen) == len(set(seen)) == (size or 1 << len(U))
    return seen


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            low = v & -v
            if low not in pivots:
                pivots[low] = v
                break
            v ^= pivots[low]
    return list(pivots.values())


def span(vectors):
    W = {0}
    for b in vectors:
        W |= {x ^ b for x in W}
    return frozenset(W)


def maximal_orbits(k, A, K):
    # Each simple summand in K is exactly the orbit of any of its nonzero
    # vectors under the whole matrix algebra. Only used on small controls.
    orbits = {}
    for x in span(K)-{0}:
        B = basis(values(M, x) for M in A)
        orbits.setdefault(span(B), B)
    small = {u: B for u, B in orbits.items() if not any(v < u for v in orbits)}
    assert sum(map(len, small.values())) == len(K)
    return small


def walk(n, eqs, expected, stats, depth=0, whole=False):
    # expected maps each current word to its independently scored first word.
    rows = p.saturated(n, eqs)
    assert points(n, eqs) == expected.keys()
    if not expected:
        assert {0} in rows and not depth
        stats['contradictions'] += 1
        return set()
    linear = [f for f in rows if all(x.bit_count() <= 1 for x in f)]
    k, R, lift = p.restrict(n, rows, linear)
    stats['affine'] += n-k
    pool = {y: expected[lift(y)] for y in points(k, R)}
    assert len(pool) == len(expected) and set(pool.values()) == set(expected.values())
    if not R:
        stats['leaves'] += 1
        return set(pool.values())
    A = p.preserving(k, p.polar_space(k, R))
    U, r, s, c = p.maximal(k, A)
    K, _ = p.trace_kernel(k, A)
    choices = maximal_orbits(k, A, K)
    assert len(choices) == c and s == len(K) and span(U) in choices
    choices[span(U)] = U
    for V in choices.values():
        options = branches(k, R, V)
        fibres = {z: {y for y in pool if values(V, y) == z} for z in options}
        assert set(options) == {values(V, y) for y in pool}
        stats['classes'] += 1
        stats['later'] += len(options)-1
        stats['domination'] += int(bool(r))
        if depth == 0 and n > 5 and V == U:
            print('first dim k, radical, K, classes, width, completion counts', k, r, s, c, len(U),
                  [len(fibres[z]) for z in options])
        covered = set()
        for z in options:
            pins = [{1 << i for i in range(k) if u >> i & 1} ^ ({0} if z >> j & 1 else set())
                    for j, u in enumerate(V)]
            m, child, back = p.restrict(k, R, pins)
            smaller = {x: pool[back(x)] for x in points(m, child)}
            assert smaller and {pool[y] for y in fibres[z]} == set(smaller.values())
            if whole or V == U:
                result = walk(m, child, smaller, stats, depth+1, whole)
            else:
                result = set(smaller.values())
            assert not (result & covered)
            covered.update(result)
        assert covered == set(expected.values())
    return covered


def witness(n, eqs, stats=None, whole=True):
    sols = points(n, eqs)
    report = stats is None
    if report:
        stats = Counter()
    assert walk(n, eqs, {x: x for x in sols}, stats, whole=whole) == sols
    if report:
        print('dim, words, branches', n, len(sols), stats)
    return sols


def small_census():
    universe = [(i*s, j*t) for i, j in combinations(range(1, 4), 2)
                for s, t in product((-1, 1), repeat=2)]
    stats = Counter()
    for mask in range(1 << 12):
        clauses = [e for i, e in enumerate(universe) if mask >> i & 1]
        eqs = binary_system(3, clauses, 917+mask)
        words = witness(3, eqs, stats)
        signed = [w for w in range(8)
                  if all(any(((w >> (abs(x)-1)) & 1) == (x > 0) for x in row) for row in clauses)]
        assert len(words) == len(signed)
        stats['total'] += len(words)
    assert stats['contradictions'] == 1699
    print('three names', stats)


def basic():
    for n, clauses in [
        (8, [(-i, -j) for i, j in combinations(range(1, 9), 2)]),
        (9, [(-1, -2), (-1, -3), (-1, -4), (-2, -3), (-2, -4), (-1, -5),
             (-6, 7), (-7, 8), (-8, 6), (-6, -5), (9, 9)]),
            (8, [(-i, -j) for i in range(1, 5) for j in range(5, 9)])]:
        witness(n, binary_system(n, clauses, 53013))


def received():
    for sign, good in product((0, 1), (True, False)):
        rows, held = encode(11, attached(good), sign, first_seed(sign))
        n, eqs, expand, gates, free = p.acquire(rows)
        assert not free and n == 11
        assert len(witness(n, eqs)) == (41 if good else 0)
        for y in points(n, eqs):
            w = expand(y)
            assert w[held] == sign and all(any(w[abs(t)] == (t > 0) for t in row) for row in rows)
        print('received', len(rows), sign, good)


def nongraph(negated):
    m = 1 << 12
    rows = initial()
    for i in range(4):
        test = {m}
        if (i >= 2) ^ negated:
            test.add(0)
        row = {x | (1 << i) for x in test}
        if i < 2:
            row ^= test
        rows.append(row)
    return rows


def bad_split():
    for t in (0, 1):
        eqs = nongraph(t)
        assert points(13, eqs) == {t << 12}
        info = p.decide(13, eqs)
        assert info[2][0] == (13, 0, 22, 2, 1, 1, 1, 1, 0)
        assert info[0] == ('outside' if t else 'verified')
    rows, held = encode(13, change(13, nongraph(0)), 1, 300)
    assert held == 185 and len(rows) == 3353
    assert sum(any(abs(x) == 81 for x in r) for r in rows) == 64
    words = []
    for flip in (False, True):
        source = [tuple(-x if flip and abs(x) == 81 else x for x in r) for r in rows]
        k, R, f, _, free = p.acquire(source)
        assert not free and k == 13
        point, = points(k, R)
        w = f(point)
        assert all(any(w[abs(x)] == (x > 0) for x in r) for r in source)
        words.append(w)
        low = p.saturated(k, R)
        U, r, s, c = p.maximal(k, p.preserving(k, p.polar_space(k, low)))
        assert U == [5823] and branches(k, low, U) == [0, 1]
        hits = []
        for bit in (0, 1):
            m, child, lift = p.restrict(k, low, [set(p.bits(U[0])) ^ ({0} if bit else set())])
            actual = points(m, child)
            assert {lift(x) for x in actual} == ({point} if bit == flip else set())
            status, found, _ = p.decide(m, child)
            assert (status == 'verified' and lift(found) == point) if actual else status == 'impossible'
            hits.append(status)
        outcome = p.read(source)[0]
        assert outcome == ('outside' if flip else 'verified')
        print('semantic only', flip, len(source), held, U, hits, outcome)
    assert {x for x in words[0] if words[0][x] != words[1][x]} == {81}


if __name__ == '__main__':
    small_census()
    basic()
    received()
    bad_split()
