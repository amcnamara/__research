"""Exact replica and period checks with full private fillings on signed NAE regions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random

from isolated_words_from_private_linear_fibers import apply, basis, combine, kernel, transpose
from joining_affine_boundary_relations_in_the_rank_three_verifier import linear_solver


def support_hull(query, q):
    """Product-weight queries restrict bits, and one sign filter imposes a parity."""
    def restricted(prefix, n, normal, target):
        zero = [int(i >= n or not (prefix >> i & 1)) for i in range(q)]
        one = [int(i >= n or (prefix >> i & 1)) for i in range(q)]
        weight = query(zero, one)
        if not normal:
            return weight if not target else 0
        signed = [v*(-1 if normal >> i & 1 else 1) for i, v in enumerate(one)]
        return (weight + (-1)**target*query(zero, signed))//2

    def extract(normal, target):
        if not restricted(0, 0, normal, target):
            return None
        word = 0
        for j in range(q):
            if not restricted(word, j+1, normal, target):
                word |= 1 << j
        assert restricted(word, q, normal, target) > 0
        return word

    anchor = extract(0, 0)
    if anchor is None:
        return None, []
    directions = []
    while True:
        for u in kernel(directions, q):
            w = extract(u, 1 ^ ((u & anchor).bit_count() & 1))
            if w is not None:
                directions.append(w ^ anchor)
                break
        else:
            return anchor, directions


def region(q, words):
    labels = [w & ((1 << q)-1) for w in words]
    counts = Counter(labels)
    pairs = Counter(b ^ c for b in labels for c in labels)

    def ordinary(a, b):
        return sum(value * prod(b[i] if w >> i & 1 else a[i] for i in range(q))
                   for w, value in counts.items())

    def doubled(a, b):
        return sum(value * prod(a[i] + (-1 if d >> i & 1 else 1)*b[i] for i in range(q))
                   for d, value in pairs.items())

    anchor, directions = support_hull(ordinary, q)
    wa, wd = support_hull(doubled, q)
    assert anchor is not None and wa == 0
    periods = kernel(wd, q)
    assert 1 << len(periods) == sum(all(counts[w] == counts[w ^ p] for w in counts)
                                    for p in range(1 << q))
    assert all(all(counts[w] == counts[w ^ p] for w in counts) for p in periods)
    fillings = {}
    for w in words:
        fillings.setdefault(w & ((1 << q)-1), w)
    return (anchor, directions, periods, counts, ordinary, fillings), doubled


def passing(w, row):
    sites, signs = row
    values = sum(((w >> v) & 1) << j for j, v in enumerate(sites)) ^ signs
    return values not in (0, 7)


def sampled_regions(rng):
    checked = 0
    for _ in range(64):
        n = rng.randrange(3, 8)
        q = rng.randint(1, n)
        rows = [(rng.sample(range(n), 3), rng.randrange(8)) for _ in range(rng.randint(1, 7))]
        losses = [sum(not passing(w, row) for row in rows) for w in range(1 << n)]
        shell = rng.choice(losses)
        words = [w for w, v in enumerate(losses) if v == shell]
        (anchor, directions, periods, counts, _, _), doubled = region(q, words)
        assert len(directions) == len(basis(w ^ anchor for w in counts))
        for _ in range(4):
            a, b = ([rng.randrange(-2, 3) for _ in range(q)] for _ in range(2))
            expected = 0
            for s in range(1 << q):
                coeff = sum(v*(-1)**((s & w).bit_count() % 2) for w, v in counts.items())
                expected += coeff**2 * prod(b[i] if s >> i & 1 else a[i] for i in range(q))
            assert expected == doubled(a, b)
            checked += 1
    return checked


def glue(regions, maps, syndrome_bits, target):
    anchors = [r[0] for r in regions]
    data_offset = 0
    for a, cols in zip(anchors, maps):
        data_offset ^= combine(cols, a)
    residual_target = target ^ data_offset
    changes = basis(combine(cols, v) for cols, r in zip(maps, regions) for v in r[1])
    if len(basis([*changes, residual_target])) != len(changes):
        return 0, None, None
    moves = [(i, p, combine(cols, p)) for i, (cols, r) in enumerate(zip(maps, regions)) for p in r[2]]
    free = basis(d for _, _, d in moves)
    quotient = []
    for u in kernel(free, syndrome_bits):
        values = [apply(changes, t) for t in [*quotient, u]]
        if len(basis(values)) > len(quotient):
            quotient.append(u)
    rank = len(quotient)
    assert rank == len(changes)-len(free)
    desired = apply(quotient, residual_target)
    partial = [{0: 1}]
    histograms = []
    for cols, (anchor, _, _, _, ordinary, _) in zip(maps, regions):
        twisted = []
        localmap = [apply(quotient, col) for col in cols]
        for char in range(1 << rank):
            signs = [(-1)**((char & x).bit_count() % 2) for x in localmap]
            twisted.append(ordinary([1]*len(cols), signs) *
                           (-1)**((char & combine(localmap, anchor)).bit_count() % 2))
        hist = [sum(val*(-1)**((sector & s).bit_count() % 2) for s, val in enumerate(twisted))
                // (1 << rank) for sector in range(1 << rank)]
        histograms.append(hist)
        step = Counter()
        for before, value in partial[-1].items():
            for sector, count in enumerate(hist):
                if count:
                    step[before ^ sector] += value*count
        partial.append(step)
    count, rem = divmod(partial[-1].get(desired, 0), 1 << len(free))
    assert not rem
    if not count:
        return 0, None, rank
    boundaries = [0]*len(maps)
    for i in reversed(range(len(maps))):
        sector = next(s for s, v in enumerate(histograms[i]) if v and partial[i].get(desired ^ s, 0))
        desired ^= sector
        boundaries[i] = next(w for w in regions[i][3]
                             if apply(quotient, combine(maps[i], w ^ anchors[i])) == sector)
    error = target
    for cols, w in zip(maps, boundaries):
        error ^= combine(cols, w)
    correction_cols = [s for _, _, s in moves]
    choice = linear_solver(transpose(correction_cols, syndrome_bits), len(moves))(error)
    assert choice is not None
    for j, (i, p, _) in enumerate(moves):
        if choice >> j & 1:
            boundaries[i] ^= p
    actual = 0
    for cols, w in zip(maps, boundaries):
        actual ^= combine(cols, w)
    assert actual == target
    return count, [r[5][w] for r, w in zip(regions, boundaries)], rank


def fano(majority):
    # Local visible positions first. The six clauses match the three K4 edge colors.
    q = 5 if majority else 3
    pairs = [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
    rows = [([a, q+i, q+j], 0) for a, matching in enumerate(pairs) for i, j in matching]
    if majority:
        rows.extend(([a, b, q+4], 4) for a, b in combinations((0, 3, 4), 2))
    return q, rows, q+4+int(majority)


def coupled_blocks(rng, half, majority):
    block_count = 2*half
    edges = [(v, (v+1)%half) for v in range(half)]
    edges += [(a+half, b+half) for a, b in edges]
    edges += [(v, v+half) for v in range(half)]
    maps = [[] for _ in range(block_count)]
    for j, (v, w) in enumerate(edges):
        maps[v].append(1 << j)
        maps[w].append(1 << j)
    dimension = len(edges)
    if majority:
        for v, cols in enumerate(maps):
            cols.extend([1 << (dimension+(v-1)%block_count), 1 << (dimension+v)])
        dimension += block_count
    q, rows, sites = fano(majority)
    words = [w for w in range(1 << sites) if all(passing(w, row) for row in rows)]
    assert len(words) == (40 if majority else 10)
    ground = set(words)
    full_periods = [p for p in range(1 << sites) if all(w ^ p in ground for w in words)]
    assert full_periods == [0, (1 << sites)-1]
    data, _ = region(q, words)
    assert len(data[2]) == (3 if majority else 1)
    # Choose signed equalities in local chart coordinates. Realize them on actual
    # printed NAE literals by switching sites in the incident blocks below.
    target = sum((rng.randint(0, 1) << j) for j in range(len(edges), dimension))
    for cols in maps:
        if rng.randrange(2):
            target ^= combine(cols, (1 << q)-1)
    shifts = [rng.randrange(1 << sites) for _ in maps]
    mismatch = target
    for cols, shift in zip(maps, shifts):
        mismatch ^= combine(cols, shift)
    for i, cols in enumerate(maps):
        for port, col in enumerate(cols):
            if col & mismatch:
                shifts[i] ^= 1 << port
                mismatch ^= col
    assert not mismatch
    regions = [data]*block_count
    count, solution, rank = glue(regions, maps, dimension, target)
    assert rank == 0 and count == 2*5**block_count*(2**block_count if majority else 1)
    physical = [w ^ s for w, s in zip(solution, shifts)]
    actual_syndrome = 0
    for cols, w, s in zip(maps, physical, shifts):
        signed_rows = [(scope, pattern ^ sum(((s >> v) & 1) << j for j, v in enumerate(scope)))
                       for scope, pattern in rows]
        assert all(passing(w, row) for row in signed_rows)
        actual_syndrome ^= combine(cols, w)
    assert actual_syndrome == 0
    assert glue(regions, maps, dimension, target ^ 1)[0] == 0
    full_image = basis(combine(cols, (1 << q)-1) for cols in maps)
    possible = basis(combine(cols, p) for cols in maps for p in data[1])
    assert len(possible)-len(full_image) == (block_count if majority else 0)
    return count


def direct_nae_controls(rng):
    scopes = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    groups = [[(j, k) for j, scope in enumerate(scopes) for k, site in enumerate(scope) if site == v]
              for v in range(4)]
    maps = [[0]*3 for _ in scopes]
    h = 0
    for occ in groups:
        for (j, a), (i, b) in zip(occ, occ[1:]):
            maps[j][a] ^= 1 << h
            maps[i][b] ^= 1 << h
            h += 1
    tables = [region(3, [w for w in range(8) if w ^ s not in (0, 7)])[0] for s in range(8)]
    for _ in range(80):
        signs = [rng.randrange(8) for _ in scopes]
        answer = sum(all(passing(w, row) for row in zip(scopes, signs)) for w in range(16))
        count, solution, rank = glue([tables[s] for s in signs], maps, h, 0)
        assert count == answer and rank == 2*len(scopes)-4+1
        if count:
            assert all((w ^ s) not in (0, 7) for w, s in zip(solution, signs))


def gap_moments(rng):
    checks = 0
    for _ in range(32):
        n, q = 6, 4
        rows = [(rng.sample(range(n), 3), rng.randrange(8)) for _ in range(5)]
        losses = [sum(not passing(w, row) for row in rows) for w in range(1 << n)]
        u = rng.randrange(1, 1 << q)
        target = rng.randrange(2)
        boundaries = [b for b in range(1 << q) if (u & b).bit_count() % 2 == target]
        best = {b: min(losses[b::1 << q]) for b in boundaries}
        estimated = 0
        for t in range(len(rows)):
            counts = Counter(w % (1 << q) for w, loss in enumerate(losses) if loss <= t)
            moments = []
            for power in (1, 2):
                total = sum(v**power for v in counts.values())
                signed = sum(v**power*(-1)**((u & b).bit_count() % 2) for b, v in counts.items())
                value = (total+(-1)**target*signed)//2
                assert value == sum(counts[b]**power for b in boundaries)
                moments.append(value)
            first, second = moments
            p = Fraction(first**2, len(boundaries)*second) if second else 0
            estimated += 1-p
            assert p <= Fraction(sum(best[b] <= t for b in boundaries), len(boundaries))
            checks += 1
        assert Fraction(sum(best.values()), len(boundaries)) <= estimated
    for width in (4, 6, 8):
        rows = []
        current = 1
        for i in range(2, width):
            y = width+i-2
            for a, b in combinations((current, i, 0), 2):
                signs = int(a == 0) | (int(b == 0) << 1) | 4
                rows.append(([a, b, y], signs))
            current = y
        rows.extend([([current, 0, 1], 0), ([current, 0, 1], 4)])
        best, fillings = {}, Counter()
        for w in range(1 << (2*width-2)):
            b = w % (1 << width)
            loss = sum(not passing(w, row) for row in rows)
            best[b] = min(loss, best.get(b, loss))
            fillings[b] += loss == 0
        assert all(v == (b in (0, (1 << width)-1)) for b, v in best.items())
        assert all(fillings[b] == 1-v for b, v in best.items())
        mean = Fraction(sum(best.values()), 1 << width)
        assert mean == Fraction(1, 1 << (width-1))
    return checks


def main():
    rng = Random(61375)
    evaluations = sampled_regions(rng)
    direct_nae_controls(rng)
    moments = gap_moments(rng)
    for half in (3, 5, 16):
        for majority in (False, True):
            coupled_blocks(rng, half, majority)
    print(f'{evaluations} signed replica evaluations; all 64 measured period groups and support hulls.')
    print(f'{moments} regional loss-shell bounds; exact compiled wide-NAE means at widths 4, 6, 8.')
    print('80 exact global signed NAE counts at residual rank five.')
    print('12 coupled YES/NO cases through 32 Fano regions; all words and corrected counts checked.')


if __name__ == '__main__':
    main()
