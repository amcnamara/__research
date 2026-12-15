"""Independent integer coefficient extraction before and after a Whitney flip.

Use the published upstream signed acquisition and geometric reader. This test
counts labelled menu tuples. Its exponential tables serve only as controls.
Set CMR_GRAPHIC as for reading_two_capacity_tests_on_the_same_hidden_slots.py.
"""
from collections import defaultdict
from functools import reduce
from itertools import combinations, product
from math import comb, factorial, prod
from operator import xor

import reading_two_capacity_tests_on_the_same_hidden_slots as public
from two_families_of_odd_demands_on_the_same_slots import fixture


def align(menus):
    # Enumerate four-subsets directly, aligning by a complete normalized set.
    idle = []
    for m in menus:
        active = set()
        for q in combinations(m, 4):
            if reduce(xor, q) == 0:
                active.update(q)
        idle.append(set(m)-active)
    pool = {u ^ min(idle[0]) for u in idle[0]}
    origins = []
    for s in idle:
        z, = [v for v in s if {v ^ w for w in pool} == s]
        origins.append(z)
    real = [{z ^ u for u in m.keys()-s} for z, s, m in zip(origins, idle, menus)]
    assert all(len(a) == 4 for a in real)
    return origins, real, pool


def direct(real, pool, radix):
    # Encode the active weight polynomial by its value at radix.
    table = {0: 1}
    for m in real:
        out = defaultdict(int)
        for w, n in table.items():
            for a in m:
                out[w ^ a] += n*radix
            for a in pool:
                out[w ^ a] += n
        table = out
    return dict(table)


def walsh(values):
    step = 1
    while step < len(values):
        for j in range(0, len(values), 2*step):
            for i in range(j, j+step):
                x, y = values[i], values[i+step]
                values[i], values[i+step] = x+y, x-y
        step *= 2


def map_span(edges, pool):
    # Embed the *entire* joint span through the displayed labelled drawing.
    # Preserve a separate coordinate per nonzero spare.
    shift = max(edges.values()).bit_length()
    image = edges | {a: 1 << (i+shift) for i, a in enumerate(sorted(pool-{0}))}
    pairs = {0: 0}
    for v, edge in image.items():
        if v in pairs:
            assert pairs[v] == edge
        else:
            pairs.update({x ^ v: y ^ edge for x, y in pairs.items()})
    assert len(set(pairs.values())) == len(pairs)
    # Compaction by a subset of vertex coordinates, without a graph solver.
    rows = {}
    for y in pairs.values():
        while y:
            p = 1 << (y.bit_length()-1)
            if p not in rows:
                rows[p] = y
                break
            y ^= rows[p]
    codes = {x: sum(1 << i for i, p in enumerate(rows) if y & p)
             for x, y in pairs.items()}
    assert set(codes.values()) == set(range(len(pairs)))
    return pairs, codes


def character_check(real, pool, radix, edges, table):
    pairs, codes = map_span(edges, pool)
    answers = []
    idle = [codes[v] for v in pool]
    use = [[codes[v] for v in m] for m in real]
    for mask in range(len(codes)):
        def moment(menu):
            return sum((-1)**(mask & w).bit_count() for w in menu)
        b = moment(idle)
        answers.append(prod(b+radix*moment(m) for m in use))
    walsh(answers)
    assert all(answers[j] == len(codes)*table.get(x, 0) for x, j in codes.items())
    assert table.keys() <= codes.keys()
    return pairs


def polynomial(q, radix):
    d, terms = 0, {}
    while q:
        q, r = divmod(q, radix)
        if r:
            terms[d] = r
        d += 1
    return terms


def expected(t, s, extra, pin):
    return {2*t-pin+h: (t if pin else 1)*comb(s-1, h)*2**(2*h+5-extra-2*pin)
            for h in range(1-pin, s, 2)}


def one_side(slots, wanted):
    # Which occupied-slot sets meet every requested vertex exactly once?
    partial = {(0, 0)}
    for i, slot in enumerate(slots):
        partial |= {(w | a, z | (1 << i)) for w, z in partial
                    for a in slot if wanted & a and not w & a}
    return {z for w, z in partial if w == wanted}


def score(menus, goal, t, s, extra, neutral, pin, flips=False):
    origins, real, pool = align(menus)
    assert len(pool) == s+neutral
    w = reduce(xor, origins, goal)
    radix = 1+prod(len(m) for m in menus)
    full = direct(real, pool, radix)
    active = direct(real, {0}, radix)
    status, word, log = public.select(menus, goal, flip=True)
    assert log[0][2] == 2*t-1 and log[0][3] == origins
    assert len(log[0][4]) == s
    _, edges = public.realize(set.union(*real))
    pairs, _ = map_span(edges, pool)
    # Strip the spare part of the target directly in these coordinates.
    g = pairs[w] & ((1 << max(edges.values()).bit_length())-1)
    v, = [x for x, y in pairs.items() if y == g]
    raw = polynomial(full.get(w, 0), radix)
    weights = polynomial(active.get(v, 0), radix)
    assert weights == expected(t, s, extra, pin)
    assert raw == ({2*t-1: t*2**(3-extra)*factorial(s)} if pin else {})
    assert reduce(xor, log[0][4], w) == v
    assert status == ("verified" if raw else "empty")
    if raw:
        assert reduce(xor, word) == goal and all(a in m for a, m in zip(word, menus))
    counts = []
    saturated = False
    for E, y in public.drawings(edges, g, flips):
        U = public.check_graph(real, E)
        assert U is not None
        counts.append(tuple(sorted(sum(bool(y & u) for u in set.union(*(a[i] for a in U)))
                                   for i in range(2))))
        if counts[-1] == (2*t-1, 2*t-1):
            saturated = True
            projections = []
            for i in range(2):
                side = [a[i] for a in U]
                projections.append(one_side(side, y & sum(set.union(*side))))
            assert all(projections) and bool(set.intersection(*projections)) == bool(pin)
        # Check rectangular products and the independent transport of the target.
        assert all({a | b for a in A for b in B} == {E[a] for a in m}
                   for (A, B), m in zip(U, real))
        assert character_check(real, {0}, radix, E, active)[v] == y
        if len(counts) == 1 or (5, 5) == counts[-1] and (5, 5) not in counts[:-1]:
            assert character_check(real, pool, radix, E, full)[v] == y
        assignment = public.minimum(U, y)
        assert len(assignment) == min(weights) and reduce(xor, assignment.values()) == y
    if flips:
        assert saturated and counts[0] == (3, 5) and (5, 5) in counts
    stats = (len(full), len(active), weights, raw, counts)
    return word, stats


def truth(system, x):
    return all(sum(x & term == term for term in row) % 2 == 0 for row in system)


def raw_case(pin):
    n, _, H, *_ = fixture(pin=pin)
    m, y, lift = public.choices(n, H)
    picked, stats = score(m, y, 3, 3, 0, False, pin, True)
    if picked:
        assert truth(H, lift(sum(U[w] for U, w in zip(m, picked))))
    print("raw", pin, stats, flush=True)


def three_rectangles():
    # Three squares meet at the vertices 1, 2 and 4. Each pair has exactly
    # one of them in common. Twist the first two around 1 and 4.
    slots = [{a | b for a in L for b in R} for L, R in
             [((1, 2), (8, 16)), ((2, 4), (32, 64)), ((4, 1), (128, 256))]]
    base, pool = 512, {512, 1024, 2048}
    D = {v ^ base: v for v in set.union(*slots)}
    T = [{v ^ base for v in m} for m in slots]
    menus = [m | pool for m in slots]
    table = direct(T, {0}, 126)
    E = {u: (v ^ 5 if v in {9, 17, 36, 68} else v) for u, v in D.items()}
    Z = public.check_graph(T, E)
    assert Z and public.check_graph(T, D)
    chart = character_check(T, {0}, 126, E, table)
    assert chart[9 ^ base] == 12 and (E, 12) in public.drawings(D, 9, True)
    assert public.minimum(Z, 9) is None and len(public.minimum(Z, 12)) == 1
    assert table[9 ^ base] == 126 and (12 ^ base) not in table
    assert public.select(menus, 9 ^ 1024 ^ 2048)[0] == 'verified'
    assert public.select(menus, 12 ^ 1024 ^ 2048)[0] == 'empty'
    # Reverse the stale-target failure on an empty trial.
    assert chart[12 ^ base] == 9
    print('three squares, stale targets 9 and 12 reverse both decisions')


def exhaustive():
    # One or three spares, dense injection and different per-slot offsets.
    from random import Random
    rng = Random(48)
    for size in (1, 3):
        r = 6+size
        columns = [(rng.getrandbits(24) << r)+(1 << j) for j in range(r)]
        offset = [rng.getrandbits(46) for _ in range(3)]
        table = [{columns[a] ^ columns[b] for a in L for b in R} for L, R in
                 [((0, 1), (3, 4, 5)), ((0, 2), (4, 5)), ((0, 1, 2), (3, 4, 5))]]
        pool = set(columns[6:])
        totals = direct(table, pool, 1024)
        assert prod(len(t)+size for t in table) < 1024
        menus = [{v ^ a for v in m | pool} for m, a in zip(table, offset)]
        found = early = spare = 0
        for i in range(1 << r):
            y = reduce(xor, (c for j, c in enumerate(columns) if i >> j & 1), 0)
            w = reduce(xor, offset, y)
            status, word, log = public.select(menus, w, flip=True)
            hit = y in totals
            assert status == ('verified' if hit else 'empty')
            if hit:
                assert reduce(xor, word) == w
                d = sum((v ^ a) not in pool for v, a in zip(word, offset))
                assert d == min(polynomial(totals[y], 1024))
                found += 1
                spare += d < log[0][2]
                early += log[-1][0] == 'flow'
        print('all targets', size, 1 << r, found, spare, early)


if __name__ == "__main__":
    three_rectangles()
    exhaustive()
    raw_case(0)
    raw_case(1)
