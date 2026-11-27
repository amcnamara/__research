"""Exact Fourier and native pinning controls for one reported guard bucket."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product

from high_girth_near_parity_moments import cubic_cover, entry_oracle
from three_hole_augmentations import two_sat


def phase(u, v):
    return (-1) ** ((u & v).bit_count() % 2)


def forward(rows, x):
    return sum(((r & x).bit_count() % 2) << j for j, r in enumerate(rows))


def transpose(rows, v):
    result = 0
    for j, r in enumerate(rows):
        if v & (1 << j):
            result ^= r
    return result


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def masks_for_sum(n, h, v, s):
    """Draw the other h-1 rows fairly and solve for one pivot row."""
    pivot = (v & -v).bit_length() - 1
    for other in product(range(1 << n), repeat=h-1):
        rows = list(other[:pivot]) + [0] + list(other[pivot:])
        rows[pivot] = transpose(rows, v) ^ s
        yield tuple(rows)


def uniform(items, mass=Fraction(1)):
    return {b: mass / len(items) for b in items} if items else {}


def check_fourier(n, h):
    size, labels = 1 << n, 1 << h
    targets = {1, size - 1}

    @cache
    def reports(rows):
        reachable = sorted({forward(rows, x) for x in range(size)})
        protected = {forward(rows, x) for x in targets}
        permitted = [b for b in reachable if b not in protected]
        # Missing mass represents abstention. The null law has a mask-dependent
        # reporting rate but, given a report, is uniform on the reachable image.
        rate = Fraction(1 + (sum(rows) % 3), 3)
        sound = uniform(permitted, rate)
        noisy = defaultdict(Fraction, {b: p * Fraction(9, 10) for b, p in sound.items()})
        noisy[forward(rows, 1)] += Fraction(1, 10)
        return {'first': {permitted[0]: Fraction(1)} if permitted else {},
                'sound': sound, 'noise': noisy, 'null': uniform(reachable, rate),
                'target': {forward(rows, 1): Fraction(1)}}

    modes = list(reports((0,) * h))
    truth = {m: [Fraction()] * size for m in modes}
    rank_bonus = {m: Fraction() for m in modes}
    matrices = singular = local_tests = 0
    for rows in product(range(size), repeat=h):
        matrices += 1
        r = rank(rows)
        singular += r < h
        kernel = 1 << (h-r)
        buckets = [forward(rows, x) for x in range(size)]
        image = set(buckets)
        assert len(image) == 1 << r
        masks = [transpose(rows, v) for v in range(labels)]
        assert masks.count(0) == kernel
        for b in image:
            for w, actual_bucket in enumerate(buckets):
                measured = sum(-phase(v, b) * phase(masks[v], w) for v in range(1, labels)
                               if masks[v])
                assert measured == kernel - labels * (actual_bucket == b)
                local_tests += 1
        for mode, law in reports(rows).items():
            assert set(law) <= image and sum(law.values()) <= 1
            for w, bucket in enumerate(buckets):
                truth[mode][w] += kernel * sum(law.values()) - labels * law.get(bucket, 0)
            rank_bonus[mode] += (kernel - 1) * sum(law.values())
    # Independent conditional generator for every Walsh query s. Each pair
    # (v,R) with R^T v=s is visited once without forming a rank or a kernel.
    f = {m: [Fraction()] * size for m in modes}
    for s in range(1, size):
        for v in range(1, labels):
            for rows in masks_for_sum(n, h, v, s):
                assert transpose(rows, v) == s
                for mode, law in reports(rows).items():
                    f[mode][s] -= sum(p * phase(v, b) for b, p in law.items())
        for mode in modes:
            f[mode][s] /= (labels - 1) * size ** (h - 1)
    spectrum = {}
    for mode in modes:
        assert all(abs(a) <= 1 for a in f[mode])
        spectrum[mode] = [sum(a * phase(s, w) for s, a in enumerate(f[mode])) / size
                          for w in range(size)]
        assert spectrum[mode] == [b / (matrices * (labels - 1)) for b in truth[mode]]
        assert sum(v*v for v in spectrum[mode]) == sum(a*a for a in f[mode]) / size
    assert all(v == 0 for v in spectrum['null'])
    assert all(spectrum['first'][w] > 0 and spectrum['sound'][w] > 0 for w in targets)
    assert spectrum['target'][1] < 0
    assert all(spectrum['noise'][w] == (9*spectrum['sound'][w] + spectrum['target'][w])/10
               for w in range(size))
    # Sound reporting has inverse-polynomial heavy targets in the theorem.
    # The finite truth table permits an exact list at its observed threshold.
    threshold = min(spectrum['sound'][w] for w in targets)
    heavy = [w for w in range(size) if abs(spectrum['sound'][w]) >= threshold]
    assert targets <= set(heavy) and len(heavy) * threshold**2 <= 1
    if h >= 2:
        assert rank_bonus['sound'] > 0
    return matrices, singular, local_tests, len(modes) * size


def native_controls():
    # The cubic cover has 108 row vertices in four base clouds of size 27.
    # Two disjoint base edges form a perfect matching. Their cover-edge
    # variables are the guards; the other cover-edge variables are right sites.
    rows, sites, girth = cubic_cover()
    ends = [[i for i, row in enumerate(rows) if row & (1 << j)] for j in range(sites)]
    assert all(len(pair) == 2 for pair in ends)
    guard_sites = [j for j, (a, b) in enumerate(ends) if (a//27, b//27) in {(0, 1), (2, 3)}]
    guard_mask = sum(1 << i for i in guard_sites)
    assert len(guard_sites) == 54 and all((row & guard_mask).bit_count() == 1 for row in rows)
    signs = [-1] + [1] * (len(rows)-1)
    total = 0
    for row in rows:
        total ^= row
    assert total == 0 and signs.count(-1) % 2 == 1 and girth >= 18
    # In degree four the forest leaf bound limits a nonempty representation
    # to at most two rows. Tabulate those entries with their physical signs.
    moments = {0: 1}
    for i, row in enumerate(rows):
        moments[row] = signs[i]
        for j in range(i):
            target = row ^ rows[j]
            if target.bit_count() <= 4:
                assert target not in moments
                moments[target] = signs[i] * signs[j]
    assert all(k == 0 or k & ~guard_mask for k in moments)
    # Spread selected guards over both base matching edges. Test the full pin
    # indicator for every pattern through degree four, and local raw completion
    # on every block whose guard has actually been assigned.
    tags = guard_sites[::8]
    raw_binaries = []
    for row, sign in zip(rows, signs):
        g = (row & guard_mask).bit_length() - 1
        u, v = [j + 1 for j in range(sites) if row & (1 << j) and j != g]
        # Preferred pattern has odd parity in the three signed truth bits, so
        # each raw forbidden corner (two true) has physical sign -sign.
        raw_binaries.append((g, sign == 1, u, v))
    pure = denom = raw = localized = 0
    for k in range(5):
        for group in combinations(tags, k):
            mask = sum(1 << i for i in group)
            assert entry_oracle(rows, signs, mask, 4) == moments.get(mask, 0)
            assert moments.get(mask, 0) == int(k == 0)
            pure += 1
            for pattern in range(1 << k):
                assignment = {j: (pattern >> i) & 1 for i, j in enumerate(group)}
                expansion = []
                for t in range(k+1):
                    for sub in combinations(group, t):
                        coeff = (-1) ** sum(assignment[j] for j in sub)
                        expansion.append((sum(1 << j for j in sub), coeff))
                numerator = sum(c * moments.get(s, 0) for s, c in expansion)
                assert Fraction(numerator, 1 << k) == Fraction(1, 1 << k)
                denom += 1
                pairs = []
                for (g, flip, u, v), row in zip(raw_binaries, rows):
                    if g in assignment:
                        active = assignment[g] ^ flip
                        pairs.extend([(-u, v), (u, -v)] if active else [(-u, -v)])
                    if k <= 1:
                        for b in range(8):
                            if ((b & 1) ^ flip) + ((b >> 1) & 1) + (b >> 2) != 2:
                                continue
                            local = (g, u-1, v-1)
                            score = sum(c * phase(b, t) * moments.get(
                                s ^ sum(1 << j for i, j in enumerate(local) if (t >> i) & 1), 0)
                                for s, c in expansion for t in range(8))
                            assert score == 0
                            localized += 1
                assert two_sat(sites, pairs) is not None
                raw += 1
    return len(rows), sites, girth, pure, denom, raw, localized


if __name__ == '__main__':
    cases = [check_fourier(n, h) for n, h in [(2, 1), (2, 2), (2, 3), (3, 2), (3, 3)]]
    matrices, singular, local, spectra = map(sum, zip(*cases))
    print(f'{matrices} matrices, {singular} row-rank deficient; {local} reachable '
          f'bucket/word identities and {spectra} independently generated Fourier coefficients.')
    rows, sites, girth, pure, denom, raw, localized = native_controls()
    print(f'{rows} signed native rows, {sites} sites, incidence girth {girth}: '
          f'{pure} left-only moment entries, {denom} positive pin denominators, '
          f'{raw} partial right 2-SAT checks, {localized} localized raw corners.')
