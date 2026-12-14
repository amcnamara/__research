"""Anisotropic binary triple and constructive witnesses with small outgoing interfaces."""

from collections import Counter
from itertools import combinations
from random import Random

from quadratic_pair_dichotomy import Forms, bits, image, parity, rank, solve_columns
from terminal_pfaffian_minors import mul


SPACE = Forms(6)
EDGES = [[(0, 1), (2, 3), (4, 5)], [(0, 5), (1, 4), (2, 5), (3, 4)], [(2, 4), (2, 5), (3, 5)]]
FORMS = [sum(SPACE.edge(i, j) for i, j in edges) for edges in EDGES]
QUADRATIC = [sum(SPACE.value(b, x) << i for i, b in enumerate(FORMS)) for x in range(64)]


def xor(vals):
    result = 0
    for x in vals:
        result ^= x
    return result


def subspaces():
    planes = {}
    for a, b, c in combinations(range(1, 64), 3):
        if a ^ b == c:
            continue
        basis = a, b, c
        mask = sum(1 << image(basis, i) for i in range(8))
        planes.setdefault(mask, basis)
    return list(planes.values())


def check_forms(planes):
    b, c, d = FORMS
    four = image(SPACE.wedge_columns(b), c)
    top = sum(bool(four & SPACE.quad[tuple(j for j in range(6) if j not in SPACE.pairs[k])])
              for k in bits(d)) % 2
    assert top == 1
    rows = [SPACE.polar_rows(form) for form in FORMS]
    assert not any(all(not parity(x & image(m, y)) for m in rows
                       for x, y in combinations(plane, 2)) for plane in planes)
    unit = tuple(1 << j for j in range(6))
    def hermitian_columns(matrix):
        return tuple(sum(mul(matrix[i][j//2], 1 << (j % 2)) << (2*i) for i in range(3))
                     for j in range(6))
    h = hermitian_columns([[0, 0, 1], [0, 0, 1], [1, 1, 0]])
    k = hermitian_columns([[0, 0, 0], [0, 0, 2], [0, 3, 0]])
    assert tuple(image(rows[0], x) for x in h) == rows[1]
    assert tuple(image(rows[0], x) for x in k) == rows[2]
    todo, pivots = [unit], {}
    while todo:
        a = todo.pop()
        word = sum(x << (6*j) for j, x in enumerate(a))
        while word and word.bit_length() in pivots:
            word ^= pivots[word.bit_length()]
        if word:
            pivots[word.bit_length()] = word
            todo.extend(tuple(image(m, x) for x in a) for m in (h, k))
    assert len(pivots) == 18


def second(w):
    return int(w & 6 == 6) | (int(w & 5 == 5) << 1) | (int(w & 3 == 3) << 2)


def cross(x, y):
    return sum((((x >> j & 1)*(y >> k & 1)) ^ ((x >> k & 1)*(y >> j & 1))) << i
               for i, (j, k) in enumerate(((1, 2), (2, 0), (0, 1))))


def linear_values(table):
    return [table[1 << j] ^ table[0] for j in range((len(table)-1).bit_length())]


def is_affine(table):
    lin = linear_values(table)
    return all(v == table[0] ^ image(lin, i) for i, v in enumerate(table))


def projection(q, x):
    return sum(parity(x & y) << j for j, y in enumerate(q))


def variation_classes(planes):
    ranks = Counter()
    examples = {}
    for plane in planes:
        moment = [0]*8
        for x, d in enumerate(QUADRATIC):
            moment[d] ^= second(projection(plane, x))
        assert is_affine(moment)
        r = rank(linear_values(moment))
        ranks[r] += 1
        examples.setdefault(r, []).append(plane)
    assert ranks == {1: 171, 2: 792, 3: 432}
    return ranks, examples


class Site:
    def __init__(self, q, local_linear, *, table=QUADRATIC):
        self.q = q
        self.value = [v ^ image(local_linear, x) for x, v in enumerate(table)]
        samples = [[x for x in range(64) if self.value[x] == d] for d in range(8)]
        barycenters = [xor(projection(q, x) for x in fiber) for fiber in samples]
        assert len(set(barycenters)) == 1 and all(len(fiber) % 2 for fiber in samples)
        self.h = barycenters[0]
        self.options = [{w: [x for x in fiber if projection(q, x) ^ self.h == w]
                         for w in range(1 << len(q))} for fiber in samples]
        self.mu = [[len(xs) % 2 for xs in cell.values()] for cell in self.options]
        self.moment = [xor(second(w) for w, flag in enumerate(row) if flag) for row in self.mu]
        assert is_affine(self.moment)

    def charts(self):
        if len(self.q) == 2:
            candidates = [0]
        else:
            variations = linear_values(self.moment)
            i, j = next((i, j) for i, j in combinations(range(1, 8), 2)
                        if all(v in (0, i, j, i ^ j) for v in variations))
            candidates = [i, j, i ^ j]
        for v in candidates:
            allowed = [w for w in range(1 << len(self.q)) if not parity(w & v)]
            basis = allowed[1:3]
            lookup = {image(basis, t): t for t in range(4)}
            offsets = [lookup[cross(m, v)] for m in self.moment]
            switches = [1 ^ self.mu[d][image(basis, z)] for d, z in enumerate(offsets)]
            assert is_affine(offsets) and is_affine(switches)
            for d, t in ((d, t) for d in range(8) for t in range(4)):
                assert self.mu[d][image(basis, t)] == int(bool(t ^ offsets[d]) == bool(switches[d]))
            yield basis, offsets, switches


def try_coupled(sites, couplings, biases, rng):
    n = len(sites)
    charts = []
    def targets(w):
        signals = [s.h ^ (image(charts[j][0], (w >> (2*j)) & 3) if j < len(charts) else 0)
                   for j, s in enumerate(sites)]
        return [d ^ xor(image(m, z) for m, z in zip(row, signals)) for d, row in zip(biases, couplings)]
    def recenter(w):
        ds = targets(w)
        return w ^ sum(chart[1][ds[i]] << (2*i) for i, chart in enumerate(charts))
    for i, s in enumerate(sites):
        for chart in s.charts():
            charts.append(chart)
            zero = recenter(0)
            cols = [recenter(1 << j) ^ zero for j in range(2*i+2)]
            if rank(cols) == len(cols):
                break
            charts.pop()
        assert len(charts) == i+1
    def original(b):
        return solve_columns(cols, b ^ zero)
    def affine_part(b):
        ds = targets(original(b))
        return sum((ch[2][ds[i]] ^ parity((b >> (2*i)) & 3)) << i for i, ch in enumerate(charts))
    constant = affine_part(0)
    coefficients = [affine_part(1 << j) ^ constant for j in range(2*n)]
    for _ in range(3):
        z = rng.randrange(1 << (2*n))
        assert affine_part(z) == constant ^ image(coefficients, z)
    free_columns, fixed = [], 0
    for i in range(n):
        mask = (1 << (i+1))-1
        for a in (0, 1):
            c = coefficients[2*i+1] ^ (a << i)
            if rank([x & mask for x in free_columns + [c]]) == i+1:
                fixed |= a << (2*i)
                free_columns.append(c)
                break
        assert len(free_columns) == i+1
    free = solve_columns(free_columns, affine_part(fixed))
    b = fixed ^ sum(((free >> i) & 1) << (2*i+1) for i in range(n))
    w = original(b)
    ds = targets(w)
    solutions = [s.options[ds[i]][image(charts[i][0], (w >> (2*i)) & 3)][0] for i, s in enumerate(sites)]
    signals = [projection(s.q, x) for s, x in zip(sites, solutions)]
    assert all(s.value[x] == biases[i] ^ xor(image(m, z) for m, z in zip(couplings[i], signals))
               for i, (s, x) in enumerate(zip(sites, solutions)))
    return solutions


def main():
    planes = subspaces()
    assert len(planes) == 1395
    check_forms(planes)
    counts, options = variation_classes(planes)
    rng = Random(543124)
    systems = by_site = 0
    for n in range(1, 12):
        for mode in ('two', 'mixed', 'three'):
            for _ in range(4):
                sites = []
                for j in range(n):
                    three = mode == 'three' or (mode == 'mixed' and rng.randrange(2))
                    q = rng.choice(options[rng.choice((1, 2))]) if three else rng.choice(planes)[:2]
                    sites.append(Site(q, [rng.randrange(8) for _ in range(6)]))
                coupling = [[[rng.randrange(8) if i != j else 0 for _ in s.q] for j, s in enumerate(sites)]
                            for i in range(n)]
                try_coupled(sites, coupling, [rng.randrange(8) for _ in range(n)], rng)
                systems += 1
                by_site += n
    print('1395 binary 3-planes fail simultaneous isotropy, algebra dimension 18, triple wedge one')
    print('rank-three channel counts by moment variation dimension', dict(sorted(counts.items())))
    print(systems, 'dense coupled witnesses with rank-two/three interfaces,', by_site, 'local blocks')


if __name__ == '__main__':
    main()
