"""Finite controls for tagged girth transfer, degree smoothing, and Boolean moments."""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import prod


def girth(scopes):
    adj = defaultdict(list)
    for row, scope in enumerate(scopes):
        for site in scope:
            adj['r', row].append(('s', site))
            adj['s', site].append(('r', row))
    best = float('inf')
    for root in adj:
        queue, distance, parent = deque([root]), {root: 0}, {root: None}
        while queue:
            v = queue.popleft()
            for u in adj[v]:
                if u not in distance:
                    parent[u], distance[u] = v, distance[v] + 1
                    queue.append(u)
                elif parent[v] != u:
                    best = min(best, distance[v] + distance[u] + 1)
    return best


def pattern(values, ids):
    return sum(((values >> i) & 1) << j for j, i in enumerate(ids))


def fiber_control():
    q = 4
    # R is a four-coordinate permutation matching; every base tuple gets its own tag.
    relation = [tuple(x ^ j for j in range(4)) for x in range(q)]
    worst = 0
    for box in product(range(1 << q), repeat=4):
        hits = sum(all(mask >> a & 1 for mask, a in zip(box, row)) for row in relation)
        worst = max(worst, abs(hits*q**4 - len(relation)*prod(mask.bit_count() for mask in box)))
    delta = Fraction(worst, len(relation) * q**4)
    full, projected, corners = [], [], []
    phi = [0, 2, 3, 1]  # This permutation and its pointwise sum with identity are nonsingular.
    odd = [p for p in range(8) if p.bit_count() % 2]
    for occurrence, f in enumerate(odd):
        for a, b, c, t in relation:
            triple = (a, q + (b ^ 1 ^ occurrence), 2*q + (c ^ 2 ^ phi[occurrence]))
            full.append(triple + ((3 + occurrence)*q + (t ^ occurrence),))
            projected.append(triple)
            corners.append(f)
    assert girth(full) == girth(projected) == 6
    assert len(set(projected)) == 4 * len(relation)
    max_raw = max_parity = Fraction(0)
    witnesses = 0
    for word in range(1 << (3*q)):
        counts = [((word >> (q*i)) & 15).bit_count() for i in range(3)]
        numer = sum(prod(n if (p >> i & 1) else q-n for i, n in enumerate(counts)) for p in odd)
        base_parity = Fraction(numer, q**3)
        loss = Fraction(sum(pattern(word, s) == f for s, f in zip(projected, corners)), len(corners))
        error = Fraction(sum(pattern(word, s).bit_count() % 2 for s in projected), len(corners))
        max_raw = max(max_raw, abs(loss-base_parity/4))
        max_parity = max(max_parity, abs(error-base_parity))
        if loss == 0:
            witnesses += 1
            assert error <= 8*delta
    assert witnesses > 0 and max_raw <= delta and max_parity <= 4*delta
    return delta, max_raw, max_parity, witnesses


def walk(t):
    def pos(x, y):
        return (x % t)*t + (y % t)
    return [[pos(x,y)]*8 + [pos(x + sign*(2*y + k), y) for sign in (-1,1) for k in (0,1)]
            + [pos(x, y + sign*(2*x + k)) for sign in (-1,1) for k in (0,1)]
            for x in range(t) for y in range(t)]


def smoothing_control():
    tests = 0
    for t in (1, 2, 3):
        q, graph = t*t, walk(t)
        incoming = Counter(j for row in graph for j in row)
        assert set(incoming.values()) == {16}
        for mask in range(1 << q):
            counts = [(mask >> j) & 1 for j in range(q)]
            for h in (1, 2, 3):
                counts = [sum(counts[j] for j in row) for row in graph]
                deviations = sorted((abs(q*v - 16**h * mask.bit_count()) for v in counts), reverse=True)
                for d in range((t-1)**2+1, q+1):
                    # All d-element choices of start vertices are bounded by the largest d deviations.
                    assert sum(deviations[:d]) * 20**h <= d * q * 16**h * 19**h
                    tests += 1
    # Explicitly emit the walk triples and count the occurrences and raw loss on three clouds.
    graph = walk(2)
    starts = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    forbidden = [0, 3, 5]
    emitted = [(i, j+4, k+8, f) for (a,b,c), f in zip(starts, forbidden)
               for i,j,k in product(graph[a], graph[b], graph[c])]
    deg = Counter(v for i,j,k,_ in emitted for v in (i,j,k))
    assert max(deg.values()) <= 16**3 and len(emitted) == len(starts)*16**3
    for word in range(0, 1 << 12, 127):
        observed = sum(pattern(word, s[:3]) == s[3] for s in emitted)
        predicted = 0
        for row, f in zip(starts, forbidden):
            predicted += prod(sum((word >> (4*layer + j) & 1) == (f >> layer & 1) for j in graph[start])
                              for layer, start in enumerate(row))
        assert observed == predicted
    return tests, len(emitted)


def moments_control():
    # Clauses are vertex stars of the Petersen graph. Every raw edge occurs twice.
    edges = [(i, (i+1)%5) for i in range(5)] + [(5+i, 5+(i+2)%5) for i in range(5)] + [(i, i+5) for i in range(5)]
    scopes = [tuple(j for j, edge in enumerate(edges) if i in edge) for i in range(10)]
    assert girth(scopes) == 10 and all(len(scope) == 3 for scope in scopes)
    rows = [sum(1 << j for j in scope) for scope in scopes]
    rhs = [-1] + [1]*9
    assert all(sum(j in scope for scope in scopes) % 2 == 0 for j in range(len(edges))) and prod(rhs) == -1
    mu = {0: 1}
    forest_checks = 0
    for size in range(1,5):
        for group in combinations(range(len(rows)), size):
            support = 0
            for i in group:
                support ^= rows[i]
            vertices = set().union(*(scopes[i] for i in group))
            components = len(vertices) - 2*size
            assert components >= 1 and support.bit_count() >= size + 2*components
            if size <= 2 and support.bit_count() <= 4:
                assert support not in mu
                mu[support] = prod(rhs[i] for i in group)
            forest_checks += 1
    monomials = [sum(1 << k for k in group) for size in range(3)
                 for group in combinations(range(len(edges)), size)]
    classes = {}
    representatives = []
    for s in monomials:
        related = [t for t in representatives if mu.get(s^t, 0)]
        assert len(related) <= 1
        if not related:
            representatives.append(s)
        t = related[0] if related else s
        classes[s] = t, mu[s^t]
    for s,t in product(monomials, repeat=2):
        u, sign = classes[s]
        v, other = classes[t]
        assert mu.get(s^t, 0) == (sign*other if u == v else 0)
    atom_checks = 0
    for row, sign, scope in zip(rows, rhs, scopes):
        for raw in range(8):
            if (-1)**raw.bit_count() == sign:
                continue
            for s in monomials:
                if s.bit_count() > 1:
                    continue
                value = 0
                for local in range(8):
                    support = sum(1 << v for i,v in enumerate(scope) if local >> i & 1)
                    value += (-1)**((local & raw).bit_count()) * mu.get(s ^ support, 0)
                assert value == 0
                atom_checks += 1
    return forest_checks, len(monomials)**2, len(representatives), atom_checks


if __name__ == '__main__':
    discrepancy, raw, wrong, witnesses = fiber_control()
    print(f'65536 four-set boxes; 4096 clone words; discrepancy {discrepancy}, raw error {raw}, parity error {wrong}, {witnesses} witnesses')
    tests, clauses = smoothing_control()
    print(f'{tests} exact walk-cloud bounds; {clauses} explicit endpoint clauses')
    groups, gram, rank, atoms = moments_control()
    print(f'{groups} forest boundary checks; {gram} exact degree-four Gram entries, rank {rank}; {atoms} forbidden-atom multiples')
