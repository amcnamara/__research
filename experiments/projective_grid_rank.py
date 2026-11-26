"""Compare max-flow, all sparse span strata, and actual multiplication-closed projective grids."""
from collections import defaultdict, deque
from itertools import combinations, product
from math import prod
from random import Random


def source_side(profits, implications):
    n = len(profits)
    s, t = n, n+1
    residual = [defaultdict(int) for _ in range(n+2)]

    def add(i, j, weight):
        residual[i][j] += weight
        residual[j][i] += 0

    inf = 1 + sum(max(0, p) for p in profits)
    for i, p in enumerate(profits):
        if p > 0:
            add(s, i, p)
        elif p < 0:
            add(i, t, -p)
    for i, j in implications:
        add(i, j, inf)
    while True:
        parent = {s: None}
        queue = deque([s])
        while queue and t not in parent:
            i = queue.popleft()
            for j, c in residual[i].items():
                if c and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if t not in parent:
            return set(parent)
        amount = inf
        j = t
        while j != s:
            i = parent[j]
            amount = min(amount, residual[i][j])
            j = i
        j = t
        while j != s:
            i = parent[j]
            residual[i][j] -= amount
            residual[j][i] += amount
            j = i


def optimal_vacancy(d, top, arrows):
    factor = sum(d)+1
    profits, implications, thresholds = [], [], []
    for v, size in enumerate(d):
        row = []
        for i in range(1, size+1):
            u = len(profits)
            profits.append(factor*(top[v]-2*i+1)+1)
            if row:
                implications.append((u, row[-1]))
            row.append(u)
        thresholds.append(row)
    for u, v in arrows:
        for i, j in product(thresholds[u], thresholds[v]):
            b = len(profits)
            profits.append(factor)
            implications.extend(((b, i), (b, j)))
    cover = source_side(profits, implications)
    return [sum(i in cover for i in r) for r in thresholds]


def verify_projective(d, top, arrows):
    pred = [[u for u, v in arrows if v == j] for j in range(len(d))]
    vacancy = optimal_vacancy(d, top, arrows)
    e = [v-w for v, w in zip(d, vacancy)]
    extras = [e[i]-sum(e[u] for u in r) for i, r in enumerate(pred)]
    assert min(extras) >= 0
    actual = sum(x*y for x, y in zip(extras, vacancy))
    s = max(d)
    reduced_s = max(1, max(d)//2)
    assert max(extras) <= reduced_s
    best_sparse = best_invariant = best_small = -1
    for dims in product(*(range(v+1) for v in d)):
        a = [sum(dims[u] for u in r) for r in pred]
        if all(x >= y for x, y in zip(dims, a)):
            total = sum((x-y)*(z-x) for x, y, z in zip(dims, a, d))
            best_invariant = max(best_invariant, total)
            if all(x-y <= reduced_s for x, y in zip(dims, a)):
                best_small = max(best_small, total)
        sparse = 0
        for r, h_in, D in zip(dims, a, d):
            values = [h*(h_in-h)+(r-h)*(D-r)+s*(h-h_in)
                      for h in range(max(0,r+h_in-D), min(r,h_in)+1)]
            sparse += max(values)
        best_sparse = max(best_sparse, sparse)
    assert actual == best_invariant == best_sparse == best_small
    return prod(v+1 for v in d)


def hereditary():
    rng = Random(496528)
    cases = box_size = 0
    while cases < 120:
        n = rng.randrange(2, 7)
        arrows = [(i,j) for i,j in combinations(range(n), 2) for _ in range(rng.choice((0,0,1,1,2)))]
        top = [rng.randrange(3) for _ in range(n)]
        d = top[:]
        for v in range(n):
            d[v] += sum(d[u] for u, w in arrows if w == v)
        if not max(d) or max(d) > 7 or prod(x+1 for x in d) > 1700:
            continue
        box_size += verify_projective(d, top, arrows)
        cases += 1
    return cases, box_size


def unit(i, j):
    return frozenset(((i,j),))


def multiply(a, b):
    out = set()
    for i, j in a:
        for k, l in b:
            if j == k:
                key = (i,l)
                if key in out:
                    out.remove(key)
                else:
                    out.add(key)
    return frozenset(out)


def hard_grid(n, edges):
    pairs = [(v,w) for a,b in edges for v,w in ((a,b),(b,a))]
    dim = n+2*len(pairs)+2
    src, sink = dim-2, dim-1
    sites = [[v] for v in range(n)] + [[n+2*i,n+2*i+1] for i in range(len(pairs))] + [[src],[sink]]
    projectors = {frozenset((i,i) for i in row) for row in sites}
    arrows = set()
    for i, (u, v) in enumerate(pairs):
        arrows.add(unit(n+2*i, u))
        arrows.add(unit(v, n+2*i+1))
    second = {multiply(a,b) for a,b in product(arrows, repeat=2)} - {frozenset()}
    radical = arrows | second | {unit(i,src) for i in range(src)} | {
        unit(sink,i) for i in range(src)} | {unit(sink,src)}
    algebra = projectors | radical
    assert all(multiply(a,b) in algebra | {frozenset()} for a,b in product(algebra, repeat=2))
    powers = []
    p = radical
    while p:
        powers.append(len(p))
        p = {multiply(a,b) for a,b in product(p, radical)} - {frozenset()}
    assert len(powers) == 4
    assert {i for z in algebra for i,j in z if j == src} == set(range(dim))
    assert {j for z in algebra for i,j in z if i == sink} == set(range(dim))
    best = 0
    for states in product(range(2), repeat=n):
        score = 0
        for i, (u,v) in enumerate(pairs):
            # Independently test the five binary subspaces at this auxiliary.
            spaces = ((0,), (0,1), (0,2), (0,3), (0,1,2,3))
            possible_lines = [C for C in spaces if len(C)==2 and
                              (not states[u] or 1 in C) and
                              (states[v] or all(not w & 2 for w in C))]
            score += len(possible_lines) == 3
        cut = sum(states[i] != states[j] for i,j in edges)
        assert score == cut
        best = max(best, score)
    return dim, len(algebra), powers, 2*dim-best


if __name__ == '__main__':
    print('hereditary projectives, enumerated dimension vectors', hereditary())
    for n, edges in [(2, [(0,1)]), (3, list(combinations(range(3),2))),
                     (4, list(combinations(range(4),2))),
                     (6, [(i,j) for i in range(3) for j in range(3,6)]),
                     (6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)])]:
        print('projective-injective dimension, algebra dimension, radical power dimensions, GR',
              hard_grid(n, edges))
