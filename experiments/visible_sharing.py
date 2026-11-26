"""Exact four-element-field checks of the cycle and cut gadgets."""

from functools import cache
from itertools import combinations, product
from random import Random


def mul(a, b):
    value = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return value ^ 7 if value & 4 else value


def matching_sum(count, edges):
    neighbors = [[] for _ in range(count)]
    for i, j, weight in edges:
        neighbors[i].append((j, weight))
        neighbors[j].append((i, weight))

    @cache
    def visit(mask):
        if not mask:
            return 1
        first = mask & -mask
        rest = mask ^ first
        answer = 0
        for j, weight in neighbors[first.bit_length() - 1]:
            if (rest >> j) & 1:
                answer ^= mul(weight, visit(rest ^ (1 << j)))
        return answer

    return visit((1 << count) - 1)


def cycle_test(graph, syndrome, weights):
    cliques = [[] for _ in syndrome]
    matching_edges = []
    next_vertex = 0
    for (i, j), (u, v) in zip(graph, weights):
        p, a, b, q = range(next_vertex, next_vertex + 4)
        next_vertex += 4
        matching_edges.extend([(p, a, v), (a, b, u), (b, q, 1)])
        cliques[i].append(p)
        cliques[j].append(q)
    for clique, parity in zip(cliques, syndrome):
        if (len(clique) % 2) != parity:
            clique.append(next_vertex)
            next_vertex += 1
        matching_edges.extend((i, j, 1) for i, j in combinations(clique, 2))
    direct = 0
    for mask in range(1 << len(graph)):
        observed = [0] * len(syndrome)
        term = 1
        for e, (i, j) in enumerate(graph):
            spin = (mask >> e) & 1
            observed[i] ^= spin
            observed[j] ^= spin
            term = mul(term, weights[e][spin])
        if tuple(observed) == syndrome:
            direct ^= term
    assert direct == matching_sum(next_vertex, matching_edges)


def cut_test():
    a = 2
    a2 = mul(a, a)
    d = 1 ^ mul(a2, a2)
    e = mul(a, 1 ^ a2)
    for x, y in product(range(2), repeat=2):
        observed = 0
        for z in range(2):
            observed ^= mul(mul(a if x != z else 1, a2 if z else 1),
                            a if y != z else 1)
        assert observed == ((d, e), (e, 0))[x][y]



def parity(x):
    return x.bit_count() % 2


def kernel_basis(rows, dimension):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    basis = []
    for free in set(range(dimension)) - pivots.keys():
        x = 1 << free
        for p in sorted(pivots):
            if parity(x & pivots[p]):
                x |= 1 << p
        basis.append(x)
    return basis


def chart_test(order, rng):
    # The first three vertices make a triangle. An extra syndrome variable
    # flips all three guards, requesting inconsistent edge parities there.
    edges = list(combinations(range(order), 2))
    d = order - 1
    r = d + 1
    masks = [(1 << u) ^ (1 << v) for u, v in edges]
    masks = [m & ((1 << d) - 1) for m in masks]
    ambient = list(range(r))
    rng.shuffle(ambient)
    shift = rng.randrange(1 << r)
    formulas = []
    for (u, v), g in zip(edges, masks):
        guard = (1 << d) if v <= 2 else 0
        # Homogeneous affine forms packed as normal + (offset << r).
        pair = [guard | (1 << r), g | (int((u, v) != (0, 1)) << r)]
        left, right = rng.sample([pair[0], pair[1], pair[0] ^ pair[1]], 2)
        transformed = []
        for f in [left, right]:
            normal = sum(1 << ambient[j] for j in range(r) if f >> j & 1)
            offset = (f >> r) ^ parity(normal & shift)
            transformed.append(normal | (offset << r))
        formulas.append(transformed)

    # L_i F = b_i g_i^T in the ambient basis. Put the b coordinates last.
    rows = []
    for i, ((f0, f1), g) in enumerate(zip(formulas, masks)):
        for h, f in enumerate((f0, f1)):
            for j in range(d):
                row = sum(1 << (k*d+j) for k in range(r) if f >> k & 1)
                if g >> j & 1:
                    row |= 1 << (r*d + 2*i + h)
                rows.append(row)
    bs = kernel_basis(rows, r*d + 2*len(edges))
    directions = []
    for i in range(len(edges)):
        lines = {(vec >> (r*d + 2*i)) & 3 for vec in bs} - {0}
        assert len(lines) == 1
        directions.append(lines.pop())

    accepted = set()
    reconstructed = set()
    for x in range(1 << r):
        x1 = x | (1 << r)
        truth = [parity(x1 & f0) | (parity(x1 & f1) << 1)
                 for f0, f1 in formulas]
        if all(truth):
            accepted.add(x)
        if all(w not in (0, b) for w, b in zip(truth, directions)):
            reconstructed.add(x)
    assert accepted == reconstructed and len(accepted) == 1 << d



def peel_test(rng):
    # Diamond graph. Its shared central edge (0,1) has no two-edge cut
    # containing it, so identifying its truth line needs a second round.
    graph = [(0, 1), (1, 2), (0, 2), (1, 3), (0, 3)]
    r = 4  # three cut-spin coordinates and a false triangle syndrome
    fm = []
    shift = rng.randrange(1 << r)
    for i, (u, v) in enumerate(graph):
        g = ((1 << u) ^ (1 << v)) & 7
        f0 = 16 | (8 if i < 3 else 0)
        f1 = g | (16 if i else 0)
        pair = rng.sample([f0, f1, f0 ^ f1], 2)
        fm.append([f ^ (parity(f & shift) << r) for f in pair])
    truth = lambda i, x: parity(fm[i][0] & x) | (parity(fm[i][1] & x) << 1)
    unknown = set(range(len(graph)))
    known = {}
    rounds = 0
    while unknown:
        # Enumerate the tiny shift space independently of the chart algorithm.
        collected = {i: set() for i in unknown}
        for u in range(1 << r):
            if any(truth(i, u) not in (0, b) for i, b in known.items()):
                continue
            changed = {i: truth(i, u) for i in unknown if truth(i, u)}
            if len(changed) <= 2:
                for i, b in changed.items():
                    collected[i].add(b)
        assert all(len(line) <= 1 for line in collected.values())
        recovered = {i: next(iter(line)) for i, line in collected.items() if line}
        assert recovered
        unknown -= recovered.keys()
        known.update(recovered)
        rounds += 1
    assert rounds == 2
    for y in range(1 << r):
        x = y | (1 << r)
        assert all(truth(i, x) for i in known) == all(
            truth(i, x) not in (0, b) for i, b in known.items())


if __name__ == '__main__':
    rng = Random(27)
    checked = 0
    graph = [(0, 1), (0, 2), (1, 2), (0, 3)]
    for syndrome in product(range(2), repeat=4):
        for _ in range(16):
            weights = [(rng.randrange(4), rng.randrange(4)) for _ in graph]
            cycle_test(graph, syndrome, weights)
            checked += 1
    cut_test()
    for order in (3, 4, 5):
        for _ in range(24):
            chart_test(order, rng)
    for _ in range(24):
        peel_test(rng)
    print('72 labelled-chart and 24 unlabelled two-round flats recovered exactly')
    print(checked, 'weighted cosets and all four cut-interaction entries passed')
