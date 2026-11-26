"""Finite checks of binary offset determinants, their pair expansions and tight splits."""

from itertools import combinations, product
from random import Random

from additive_blocks import basis
from affine_offsets import core, evaluation, parity


def row_at(site, selector):
    value = 0
    for j, row in enumerate(site):
        if selector >> j & 1:
            value ^= row
    return value


def full_rank(rows):
    return int(len(basis(rows)) == len(rows))


def without_column(row, k):
    return (row % (1 << k)) | ((row >> (k + 1)) << k)


def pair_parts(sites, k):
    active = [i for i, site in enumerate(sites) if any(row >> k & 1 for row in site)]
    edges = set()
    for i, j in combinations(active, 2):
        remaining = [[without_column(a, k) for a in site] for h, site in enumerate(sites) if h not in (i, j)]
        if any(full_rank(rows) for rows in product(*remaining)):
            edges.add((i, j))
    vertices = sorted({v for edge in edges for v in edge})
    groups = []
    for v in vertices:
        for group in groups:
            if (group[0], v) not in edges:
                group.append(v)
                break
        else:
            groups.append([v])
    for i, j in combinations(vertices, 2):
        assert ((i, j) in edges) == all(not (i in group and j in group) for group in groups)
    return groups


def symplectic_pairs(matrix):
    rows = matrix[:]
    pairs = []
    while any(rows):
        i = next(i for i, row in enumerate(rows) if row)
        j = (rows[i] & -rows[i]).bit_length() - 1
        a, c = rows[j], rows[i]
        pairs.append((a, c))
        for h in range(len(rows)):
            rows[h] ^= (c if a >> h & 1 else 0) ^ (a if c >> h & 1 else 0)
    return pairs


def decomposition(sites, r):
    cuts = []
    terms = []
    for k in range(r):
        groups = pair_parts(sites, k)
        cut = set(groups[0]) if groups else set()
        cuts.append(cut)
        # On part labels 1..p-1 the residual pairing is the clique adjacency.
        p = len(groups)
        remaining = sum(1 << j for j in range(1, p))
        matrix = [remaining ^ (1 << h) if h else 0 for h in range(p)]
        factors = symplectic_pairs(matrix)
        assert len(factors) == max(0, (p - 1) // 2)
        for a, c in factors:
            vectors = [sum(1 << v for j, group in enumerate(groups) if bits >> j & 1 for v in group)
                       for bits in (a, c)]
            terms.append((k, *vectors))
    return cuts, terms


def tensor(rows, scalars, r):
    return sum(all(parity(row & x) ^ c for row, c in zip(rows, scalars)) for x in range(1 << r)) % 2


def test_determinants():
    rng = Random(62417)
    trials = strata = passed = 0
    counts = [0, 0, 0]
    while trials < 260:
        r = rng.randint(1, 5)
        sites = [[rng.randrange(1 << r) for _ in range(2)] for _ in range(r + 1)]
        d, indices = core(sites)
        if d != 1 or len(indices) != r + 1:
            continue
        trials += 1
        cuts, terms = decomposition(sites, r)
        counts[min(2, len(terms))] += 1
        offsets = [[rng.randrange(4) for _ in sites] for _ in range(2)]
        for _ in range(48):
            choices = [rng.randrange(1, 4) for _ in sites]
            rows = [row_at(site, u) for site, u in zip(sites, choices)]
            b, c = [[parity(val & u) for val, u in zip(offset, choices)] for offset in offsets]
            lhs = tensor(rows, b, r)
            translated = [row | ((bi ^ ci) << r) for row, bi, ci in zip(rows, b, c)]
            assert lhs ^ tensor(rows, c, r) == full_rank(translated)
            g = [sum((row >> k & 1) * (i in cut) for k, cut in enumerate(cuts)) % 2
                 for i, row in enumerate(rows)]
            rhs = full_rank([row | ((bi ^ gi) << r) for row, bi, gi in zip(rows, b, g)])
            for k, a, c_label in terms:
                lifted = []
                for i, row in enumerate(rows):
                    val = without_column(row, k)
                    if row >> k & 1:
                        val |= ((a >> i & 1) << (r - 1)) | ((c_label >> i & 1) << r)
                    lifted.append(val)
                rhs ^= full_rank(lifted)
            assert lhs == rhs
            passed += 1
        strata += sum(len(cut) for cut in cuts)
    return trials, passed, counts, strata


def test_splits():
    rng = Random(691)
    splits = empty = real = false = 0
    for _ in range(1100):
        r = rng.randrange(2, 6)
        sites = [[rng.randrange(1 << r) for _ in range(rng.choice((1, 2, 2, 3)))] for _ in range(r + 1)]
        d, indices = core(sites)
        if d != 1 or len(indices) != len(sites):
            continue
        vals = [[evaluation(site, x) for x in range(1 << r)] for site in sites]
        offsets = [rng.randrange(1 << len(site)) for site in sites]
        for size in range(1, r):
            for side in combinations(range(r+1), size):
                rows = [row for i in side for row in sites[i]]
                if len(basis(rows)) != size:
                    continue
                left = [i for i in range(r+1) if i not in side]
                boundary_images = {evaluation(rows, x) for x in range(1 << r)}
                live_a = {evaluation(rows, x) for x in range(1 << r) if all(vals[i][x] != offsets[i] for i in left)}
                live_b = {evaluation(rows, x) for x in range(1 << r) if all(vals[i][x] != offsets[i] for i in side)}
                missing = boundary_images - live_a
                assert live_b
                common_rank = len(basis(rows)) + len(basis([a for i in left for a in sites[i]])) - r
                assert not missing or len(missing) * (1 << common_rank) == len(boundary_images)
                if missing:
                    base = min(missing)
                    direction = {x ^ base for x in missing}
                    assert len(basis(direction)) == len(direction).bit_length() - 1
                expected = any(all(site[x] != off for site, off in zip(vals, offsets)) for x in range(1 << r))
                assert bool(live_a & live_b) == expected
                splits += 1
                empty += not missing
                real += bool(missing)
                false += not expected
    return splits, empty, real, false


if __name__ == "__main__":
    print("strict cores, sampled row evaluations, 0/1/multiple correction counts, cut incidences:", test_determinants())
    print("tight splits, full A projections, actual holes, unsatisfiable parents:", test_splits())
