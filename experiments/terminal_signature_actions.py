"""Check terminal signature actions, the sixteen paired searches and twin obstructions."""

from collections import Counter
from itertools import permutations, product
from random import Random

from terminal_pfaffian_minors import mul, pfaffian


VECTORS = tuple(product(range(2), repeat=4))
ZERO = (0, 0, 0, 0)
BORDERS = ((0, 6, 3, 5), (2, 4, 1, 7))
RECODINGS = tuple((1 | (s << 1), m << 1, n << 1)
                  for s in range(4) for m, n in permutations((1, 2, 3), 2))


def parity(mask):
    return mask.bit_count() % 2


def dot(rows, label):
    return sum(parity(k & label) << i for i, k in enumerate(rows))


def pairing(e, o):
    return sum(u*v for u, v in zip(e, reversed(o))) % 2


def signatures(graph, labels):
    n = len(graph)
    matrix = [row + [(label >> j) & 1 for j in range(3)]
              for row, label in zip(graph, labels)]
    matrix.extend([[(label >> j) & 1 for label in labels] + [0]*3 for j in range(3)])
    pf = pfaffian(matrix)
    return [tuple(pf(s | (u << n)) for u in BORDERS[parity(s)]) for s in range(1 << n)]


def direction(v, odd):
    a, b, c, d = v
    p, q = a | (b << 1), c | (d << 1)
    if odd:
        q ^= p
    if p == q == 0:
        return -1
    return next((t for t in range(4) if p == mul(t, q)), 4)


def action(v, odd, rows, wedge):
    a, b, c, d = v
    m, n, s = (row >> 1 for row in (rows[1], rows[2], rows[0]))
    ab = a | (b << 1)
    if odd:
        return parity(m & ab), parity(n & ab), c ^ parity(s & ab) ^ (wedge*d), d
    cd = (c ^ ((s >> 1)*b)) | ((d ^ ((s & 1)*b)) << 1)
    return a ^ (wedge*b), b, parity(m & cd), parity(n & cd)


def augment(v, odd, alpha, beta):
    coeffs = dict(zip(BORDERS[odd], v))
    return tuple(sum(coeffs[u ^ (1 << j)] for j in range(3)
                     if ((alpha if u & (1 << j) else beta) >> j) & 1) % 2
                 for u in BORDERS[1-odd])


def plane(x, y):
    return {v for v in VECTORS if v[2] | (v[3] << 1) == (x*v[0]) ^ (y*v[1])}


PLANES = {(x, y): plane(x, y) for x, y in product(range(4), repeat=2)}
DUALS = {xy: {v for v in VECTORS if all(not pairing(e, v) for e in lattice)}
         for xy, lattice in PLANES.items()}


def find_chart(x, y):
    if not x:
        h = 1 ^ (y >> 1)
        rows = (1 | ((1 ^ h) << 1) | ((y & 1) << 2), 6, 2)
        return (2 ^ h, 2), rows
    for rows in RECODINGS:
        if all((direction(action(v, 0, rows, 0), 0) == 2) ==
               (v != ZERO and v in PLANES[x, y]) for v in VECTORS):
            return None, rows
    raise AssertionError((x, y))


def check_planes():
    involution = (0, 4, 2, 3, 1)
    for t, u in enumerate(involution):
        even = [v for v in VECTORS if direction(v, 0) == t]
        assert {v for v in VECTORS if all(not pairing(e, v) for e in even)} == {
            v for v in VECTORS if v == ZERO or direction(v, 1) == u}
    distinct_actions = set()
    complete = set()
    for wedge, rows in product(range(2), RECODINGS):
        image = tuple(action(v, 0, rows, wedge) for v in VECTORS)
        distinct_actions.add(image)
        for e, o in product(VECTORS, repeat=2):
            assert pairing(e, o) == pairing(action(e, 0, rows, wedge), action(o, 1, rows, wedge))
        for t in (2, 3):
            pre = {ZERO} | {v for v, w in zip(VECTORS, image) if direction(w, 0) == t}
            complete.update(k for k, lattice in PLANES.items() if lattice == pre)
    assert len(distinct_actions) == 48 and complete == {k for k in PLANES if k[0]}
    for xy in PLANES:
        aux, rows = find_chart(*xy)
        for p, v in product(range(2), VECTORS):
            new = augment(v, p, *aux) if aux else v
            q = p ^ int(bool(aux))
            new = action(new, q, rows, 0)
            assert (direction(new, q) == 0) == (direction(v, p) == 0)
            assert (direction(new, q) == 2) == (v != ZERO and v in (DUALS if p else PLANES)[xy])
    for alpha, beta in product(range(8), repeat=2):
        if parity(alpha & beta):
            for e, o in product(VECTORS, repeat=2):
                assert pairing(e, o) == pairing(augment(o, 1, alpha, beta), augment(e, 0, alpha, beta))
        else:
            for odd in range(2):
                image = {augment(v, odd, alpha, beta) for v in VECTORS}
                assert len(image) == (4 if alpha or beta else 1)


def graph_update(graph, labels, k):
    return [[edge ^ ((i != j) * parity(labels[i] & dot(k, labels[j])))
             for j, edge in enumerate(row)] for i, row in enumerate(graph)]


def with_aux(graph, labels, alpha, beta):
    edges = [parity(beta & v) for v in labels]
    return [row + [e] for row, e in zip(graph, edges)] + [edges + [0]], labels + [alpha]


def make_graph(n, pairs):
    graph = [[0]*n for _ in range(n)]
    for i, j in pairs:
        graph[i][j] = graph[j][i] = 1
    return graph


def check_actual():
    rng = Random(44021)
    representatives = {}
    checks = 0
    for _ in range(55):
        n = rng.randrange(3, 7)
        graph = make_graph(n, [(i, j) for i in range(n) for j in range(i) if rng.randrange(2)])
        labels = [rng.randrange(8) for _ in range(n)]
        old = signatures(graph, labels)
        for s, v in enumerate(old):
            key = (parity(s), v)
            if key not in representatives:
                ids = [i for i in range(n) if s & (1 << i)]
                representatives[key] = [[graph[i][j] for j in ids] for i in ids], [labels[i] for i in ids]
        rows = rng.choice(RECODINGS)
        wedge = rng.randrange(2)
        changed = graph_update(graph, labels, (0, 4*wedge, 2*wedge))
        later = signatures(changed, [dot(rows, v) for v in labels])
        for s, v in enumerate(old):
            assert later[s] == action(v, parity(s), rows, wedge)
        alpha, beta = rng.randrange(8), rng.randrange(8)
        other = signatures(*with_aux(graph, labels, alpha, beta))
        for s, v in enumerate(old):
            assert other[s | (1 << n)] == augment(v, parity(s), alpha, beta)
        checks += 2*len(old)
    assert len(representatives) == 32
    twins = 0
    for a, b, c, d in product(range(2), repeat=4):
        k = (a | (b << 1) | (c << 2), b | (b << 1) | (d << 2), c | (d << 1) | (c << 2))
        vv = next((v for v in range(8) if parity(v & dot(k, v))), None)
        if vv is None:
            continue
        for (_, sig), (core, labs) in representatives.items():
            labs = labs + [vv, vv]
            new_graph = [row + [0, 0] for row in core] + [[0]*len(core) + [0, 1], [0]*len(core) + [1, 0]]
            old_graph = graph_update(new_graph, labs, k)
            assert signatures(old_graph, labs)[-1] == ZERO
            assert signatures(new_graph, labs)[-1] == sig
            twins += 1
    assert twins == 14*32
    return checks, twins


def case_stats(graph, labels):
    nuisance = [0]*4
    coeffs = Counter()
    total = 0
    for s, v in enumerate(signatures(graph, labels)):
        p = parity(s)
        t = direction(v, p)
        total += t == 0
        if t in (2, 3):
            nuisance[t-2] += 1
        if t in (1, 4):
            nuisance[2 + ((t == 4) ^ p)] += 1
        if v != ZERO:
            for k, lattice in (DUALS if p else PLANES).items():
                coeffs[k] += v in lattice
    return total, nuisance, coeffs


def check_examples():
    for graph, labels, answer, counts in [
            (make_graph(3, [(0, 1), (0, 2)]), [7, 3, 5], 0, [2, 4, 1, 1]),
            (make_graph(3, [(0, 1), (0, 2), (1, 2)]), [3, 5, 7], 1, [2, 2, 2, 1])]:
        original = case_stats(graph, labels)
        assert original[:2] == (answer, counts) and not original[2][1, 1]
        for _ in range(3):
            i = len(labels)
            graph = [row + [int(j == 0), 0] for j, row in enumerate(graph)]
            graph.extend([[1] + [0]*(i-1) + [0, 1], [0]*i + [1, 0]])
            labels += [0, 0]
        target, fixed, coeffs = case_stats(graph, labels)
        assert not coeffs[1, 1] and all(n >= 8*m for m, n in zip(counts, fixed))
        assert bool(answer) == bool(target)


if __name__ == '__main__':
    check_planes()
    checks, twins = check_actual()
    check_examples()
    print(f'48 linear charts, 12 directly reached complements, 16 with a pinned auxiliary; '
          f'{checks} direct-Pfaffian action tests, {twins} null-twin examples, two connected separations')
