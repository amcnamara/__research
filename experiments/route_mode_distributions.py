"""Exact DPP laws, negative association, and physical two-route controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random


def determinant(matrix):
    if not matrix:
        return 1
    a = [row[:] for row in matrix]
    sign = 1
    last = 1
    for j in range(len(a)-1):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign *= -1
        div = a[j][j]
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                v = a[i][k]*div-a[i][j]*a[j][k]
                if isinstance(v, int) and isinstance(last, int):
                    assert v % last == 0
                    a[i][k] = v//last
                else:
                    a[i][k] = v/last
        last = div
    return sign*a[-1][-1]


def inverse(matrix):
    n = len(matrix)
    a = [[F(x) for x in row]+[F(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        scale = a[j][j]
        a[j] = [x/scale for x in a[j]]
        for i in range(n):
            if i != j:
                scale = a[i][j]
                a[i] = [x-scale*y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def dpp_matrix(n, rank, seed, scales):
    rng = Random(seed)
    v = [[scales[i]*rng.randint(-5, 5) for _ in range(rank)] for i in range(n)]
    gram = [[sum(row[i]*row[j] for row in v) for j in range(rank)] for i in range(rank)]
    gi = inverse(gram)
    left = [[sum(x*y for x, y in zip(row, col)) for col in zip(*gi)] for row in v]
    k = [[sum(x*y for x, y in zip(row, other)) for other in v] for row in left]
    assert all(sum(k[i][h]*k[h][j] for h in range(n)) == k[i][j]
               for i in range(n) for j in range(n))
    atoms = {}
    for s in combinations(range(n), rank):
        mass = determinant([v[i] for i in s])**2
        if mass:
            atoms[sum(1 << i for i in s)] = mass
    assert sum(atoms.values()) == determinant(gram)
    return k, atoms


def minormass(k, idx):
    return determinant([[k[i][j] for j in idx] for i in idx])


def dpp_checks(connectors, blocks, length, rank, seed, scales):
    num = connectors*blocks
    n = len(scales)
    assert n >= num*length
    k, atoms = dpp_matrix(n, rank, seed, scales)
    assert any(k[i][j] != 0 for i in range(connectors*length)
               for j in range(connectors*length, n))
    paths = [((1 << length)-1) << (length*j) for j in range(num)]
    total = sum(atoms.values())
    patterns = Counter()
    for w, mass in atoms.items():
        intact = sum(1 << j for j, p in enumerate(paths) if w & p == p)
        patterns[intact] += mass
    probs = [F(sum(w for pat, w in patterns.items() if pat >> j & 1), total) for j in range(num)]
    for j, p in enumerate(probs):
        assert p == minormass(k, range(j*length, (j+1)*length))
    controls = 0
    for mask in range(1 << num):
        ids = [j for j in range(num) if mask >> j & 1]
        increasing = F(sum(w for pat, w in patterns.items() if (pat & mask) == mask), total)
        decreasing = F(sum(w for pat, w in patterns.items() if not (pat & mask)), total)
        assert increasing <= prod(probs[j] for j in ids)
        assert decreasing <= prod(1-probs[j] for j in ids)
        if len(ids) <= 2:
            assert increasing == minormass(k, [j*length+h for j in ids for h in range(length)])
        controls += 2
    means, favorites, majority = [], [], []
    for b in range(blocks):
        taps = probs[b*connectors:(b+1)*connectors]
        means.append(sum(taps)/connectors)
        favorites.append(int(means[-1] >= F(1, 2)))
        majority.append(int(2*sum(p >= F(1, 2) for p in taps) >= connectors))
    q = {}
    for bits in product(range(2), repeat=blocks):
        required = sum((((1 << connectors)-1) << (i*connectors)) for i, b in enumerate(bits) if b)
        value = F(patterns[required], total)
        q[bits] = value
        simple_k = sum(a != b for a, b in zip(bits, majority))
        strong_k = sum(a != b for a, b in zip(bits, favorites))
        assert value**4 * 2**(connectors*simple_k) <= 1
        assert value**2 * 2**(connectors*strong_k) <= 1
        R = prod(p if b else 1-p for p, b in zip(means, bits))
        assert value**2 <= R**connectors
    return controls, tuple(favorites), tuple(majority), q


def is_tree(vertices, edges, chosen):
    if len(chosen) != vertices-1:
        return False
    parent = list(range(vertices))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i in chosen:
        x, y = (root(v) for v in edges[i])
        if x == y:
            return False
        parent[x] = y
    return True


def distance(vertices, edges, chosen):
    adj = [[] for _ in range(vertices)]
    for i in chosen:
        a, b = edges[i]
        adj[a].append(b)
        adj[b].append(a)
    queue = [(0, -1, 0)]
    while queue:
        u, prev, d = queue.pop()
        if u == vertices-1:
            return d
        queue.extend((v, u, d+1) for v in adj[u] if v != prev)
    raise AssertionError("disconnected tree")


def ladder(r, length):
    vertex = lambda i, side: 1+2*i+side
    last = 2*r+1
    edges = [(vertex(i, 0), vertex(i, 1)) for i in range(r)]
    cuts = []
    for j in range(r+1):
        options = []
        for side in range(2):
            i = len(edges)
            left = 0 if j == 0 else vertex(j-1, side)
            right = last if j == r else vertex(j, side)
            edges.append((left, right))
            options.append(i)
        if j % 2:
            options.reverse()
        cuts.append(options)
    physical, paths = [], []
    free = last+1
    for x, y in edges:
        sites = (x, *range(free, free+length-1), y)
        free += length-1
        paths.append(tuple(range(len(physical), len(physical)+length)))
        physical.extend(zip(sites, sites[1:]))
    return last+1, edges, cuts, free, physical, paths


def physical_ladder(r, length):
    n, e, cuts, nv, physical, paths = ladder(r, length)
    m = r+1
    true = {}
    for chosen in combinations(range(len(e)), n-1):
        if not is_tree(n, e, chosen):
            continue
        chosen = set(chosen)
        d = distance(n, e, chosen)
        omitted = sorted(set(range(len(e)))-chosen)
        for holes in product(range(length), repeat=len(omitted)):
            off = {paths[i][x] for i, x in zip(omitted, holes)}
            atom = frozenset(set(range(len(physical)))-off)
            assert is_tree(nv, physical, atom)
            true[atom] = 2**(length*d)
    high = max(true.values())
    optimal = {w for w, wt in true.items() if wt == high}
    qstar = {w: F(1, len(optimal)) for w in optimal}
    assert len(optimal) == 2*length**m
    q = {}
    for choices in product(range(2), repeat=m):
        for holes in product(range(length), repeat=m):
            # A route (=0) keeps its A path intact, omitting one edge on the B path.
            off = {paths[cut[1-choice]][h] for cut, choice, h in zip(cuts, choices, holes)}
            atom = frozenset(set(range(len(physical)))-off)
            assert atom in true
            q[atom] = prod(F(4 if not s else 1, 5*length) for s in choices)
            assert (atom in optimal) == (len(set(choices)) == 1)
    assert sum(q.values()) == 1
    overlap = sum(min(p, q.get(w, 0)) for w, p in qstar.items())
    t = F(4, 5)
    assert overlap == min(F(1, 2), t**m)+min(F(1, 2), (1-t)**m)
    # Codimension-one projection proof on each physical cut, u_A=1, u_B=2.
    u = [1]*length+[2]*length
    cut_kernel = [[int(i == j)-F(x*y, 5*length) for j, y in enumerate(u)]
                  for i, x in enumerate(u)]
    for i in range(2*length):
        assert minormass(cut_kernel, [j for j in range(2*length) if j != i]) == F(u[i]**2, 5*length)
    # Positive Rayleigh violation in the ideal target on individual physical edges.
    i, j = (paths[cuts[cut][0]][0] for cut in range(2))
    p1 = sum(v for w, v in qstar.items() if i in w)
    p2 = sum(v for w, v in qstar.items() if j in w)
    both = sum(v for w, v in qstar.items() if i in w and j in w)
    assert both-p1*p2 == F(1, 4*length**2)
    eta = 1-F(high*len(optimal), sum(true.values()))
    return len(true), len(optimal), 1-overlap, eta


def k4_test():
    es = list(combinations(range(4), 2))
    trees = [s for s in combinations(range(6), 3) if is_tree(4, es, s)]
    # Here the two terminal labels are 0 and 1; exclusive edge sets are 02,13 vs 03,12.
    ham = [(1, 4, 5), (2, 3, 5)]
    assert len(trees) == 16 and all(s in trees for s in ham)

    def tv(weights):
        z = {s: prod(weights[i] for i in s) for s in trees}
        total = sum(z.values())
        return 1-sum(min(F(1, 2), F(z[s], total)) for s in ham)
    for weights in product((1, 2, 4), repeat=6):
        v = tv(weights)
        assert (1+v)**2 >= 2
    t = F(408, 577)
    near = tv((F(1, 10**7), t, 1-t, 1-t, t, 10**7))
    assert 2 <= (1+near)**2 <= F(20001, 10000)
    return 3**6, float(near)


def opposite_directions():
    # Independent rank-one projections pair a connector of one block with
    # a connector of the other. Their modes request opposite monotonicities.
    a, b, m = 99, 100, 3
    p = F(a*a, a*a+b*b)
    q = F(a*b, a*a+b*b)
    kernel = [[p, q], [q, 1-p]]
    assert minormass(kernel, (0, 1)) == 0
    mass = p**m
    assert p < F(1, 2) and mass > p**(2*m)
    assert mass <= F(1, 2**m) and mass > F(94, 100*2**m)
    return mass


def main():
    checks, favorites, majority, _ = dpp_checks(2, 3, 2, 7, 97531, [19]*4+[1]*4+[3]*4)
    assert len(set(favorites)) == 2
    more = []
    counts = []
    for i in range(3):
        scales = [[11]*3+[2]*3+[4]*3, [2]*3+[9]*3+[2]*3, [2]*3+[4]*3+[7]*3][i]
        add, fav, maj, masses = dpp_checks(3, 3, 1, (4, 6, 7)[i], 157+i, scales+[3, 4])
        counts.append((fav, maj))
        more.append(masses)
        checks += add
    # Arbitrary cross-block kernels, mixed with nonuniform rational weights.
    # On equal sector mass p*=1/8 the dominance bound is overlap^(m/(m-2)) <= M*p*.
    mix = [F(1, 6), F(1, 3), F(1, 2)]
    overlap = sum(min(F(1, 8), sum(w*qm[s] for qm, w in zip(more, mix))) for s in more[0])
    assert overlap > F(1, 100) and overlap**3 <= F(3, 8)

    # Integer-count large-block Hamming envelope at r=31, outside distance B/8.
    b, m = 32, 32
    tail = sum(F(comb(b, k), 2**(m*k//2)) for k in range(b//8+1, b+1))
    fair_ball = F(sum(comb(b, k) for k in range(b//8+1)), 2**b)
    assert tail < F(1, 2**61) and fair_ball < F(1, 2**16)
    print("exact disjoint monotone-event checks", checks, "subdivided favorites", favorites, majority)
    print("three further dense projection kernels, mean/majority favorites", counts)
    print("three-DPP mixture overlap with eight fair sectors", float(overlap))
    print("opposite unfavored directions, three coupled path pairs", float(opposite_directions()))
    print("r=31, B=32 outside ball bound and fair ball mass", float(tail), float(fair_ball))
    print("r=2, L=3 physical trees, optimal lifts, biased comparison TV, full target buffer",
          physical_ladder(2, 3))
    print("K4 edge-product checks and near-optimal TV", k4_test())


if __name__ == "__main__":
    main()
