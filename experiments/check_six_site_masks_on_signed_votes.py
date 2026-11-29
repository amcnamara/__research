"""Local half-slice tests and full physical cost of affine masks on signed votes."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import clause_weight


def observation(mask, sites):
    return sum(((mask >> site) & 1) << i for i, site in enumerate(sites))


def slice_counts(n, k, sites, values):
    """Number of weight-k words with the specified ordered observation."""
    left = k - values.bit_count()
    return comb(n-len(sites), left) if 0 <= left <= n-len(sites) else 0


def affine_masks(n, target):
    # Map each type class bijectively to one level of the first coordinate.
    levels = [iter(range(bit, n, 2)) for bit in (0, 1)]
    labels = [next(levels[(target >> i) & 1]) for i in range(n)]
    full = (1 << n)-1
    masks = []
    for a in range(1, n):
        mask = sum(((a & z).bit_count() % 2) << i for i, z in enumerate(labels))
        masks.extend((mask, full ^ mask))
    assert masks[0] == target and len(set(masks)) == 2*(n-1)
    return masks


def functional_controls(n):
    rng = Random(6060+n)
    targets = [sum(1 << i for i in rng.sample(range(n), n//2)) for _ in range(3)]
    parts = [affine_masks(n, x) for x in targets]
    queries = [s for width in range(4) for s in combinations(range(n), width)]
    marginals = 0
    for masks in parts:
        for s in queries:
            seen = Counter(observation(mask, s) for mask in masks)
            for v in range(1 << len(s)):
                assert seen[v]*comb(n, n//2) == len(masks)*slice_counts(n, n//2, s, v)
                marginals += 1

    # Independently exhaust all six-site observations on a three-part fixture.
    six = 0
    nine = 0
    if n == 4:
        for width in (2, 3):
            for sites in product(combinations(range(n), width), repeat=3):
                projections = [[observation(m, s) for m in part] for part, s in zip(parts, sites)]
                seen = Counter(product(*projections))
                for values in product(range(1 << width), repeat=3):
                    count = prod(slice_counts(n, n//2, s, v) for s, v in zip(sites, values))
                    assert seen[values]*comb(n, n//2)**3 == count*len(parts[0])**3
                    six += width == 2
                    nine += width == 3
    if n == 8:
        target = sum((i & 1) << i for i in range(n))
        plane = (0, 1, 2, 3)
        assert all(observation(mask, plane).bit_count() % 2 == 0 for mask in affine_masks(n, target))
        assert slice_counts(n, n//2, plane, 1) > 0

    translates = Counter()
    energy = 0
    even_majorant = 0
    for masks in product(*parts):
        overlaps = tuple(n-2*(m ^ x).bit_count() for m, x in zip(masks, targets))
        joined = prod(overlaps)
        energy += joined**2
        bound = joined**2*(n**3+joined)
        assert bound >= 2*n**9*int(joined == n**3)
        even_majorant += bound
        if all(abs(a) == n for a in overlaps):
            translates[tuple(a < 0 for a in overlaps)] += 1
    size = len(parts[0])**3
    assert sorted(translates.values()) == [1]*8
    assert F(sum(c for g, c in translates.items() if sum(g) % 2 == 0), size) == F(1, 2*(n-1)**3)
    assert F(energy, n**6*size) == F(sum(translates.values()), size) == F(1, (n-1)**3)
    assert F(even_majorant, 2*n**9*size) == F(1, 2*(n-1)**3)

    # Expand the same moment using only one- and two-site slice marginals.
    for x in targets:
        numerator = sum((-1)**(((x >> i) ^ (x >> j)) & 1)*(1 if i == j else F(-1, n-1))
                        for i, j in product(range(n), repeat=2))
        assert numerator/n**2 == F(1, n-1)
    # Under the uniform slice, distance 2j from any fixed balanced type has this shell count.
    shell = [(n-4*j, comb(n//2, j)**2) for j in range(n//2+1)]
    assert sum(a**3*count for a, count in shell) == 0
    for triple in product(shell, repeat=3):
        joined = prod(a for a, _ in triple)
        assert joined**2*(n**3+joined) >= 2*n**9*int(joined == n**3)
    return marginals, six, nine, size


def field_maps(n, modulus):
    def multiply(a, b):
        value = 0
        while b:
            if b & 1:
                value ^= a
            a <<= 1
            if a & n:
                a ^= modulus
            b >>= 1
        return value

    return [tuple(multiply(a, z) ^ c for z in range(n))
            for a in range(1, n) for c in range(n)]


def move(mask, permutation):
    return sum(((mask >> i) & 1) << j for i, j in enumerate(permutation))


def field_controls(n, modulus):
    maps = field_maps(n, modulus)
    pairs = set(permutations(range(n), 2))
    assert maps.count(tuple(range(n))) == 1
    for i, j in pairs:
        assert {(p[i], p[j]) for p in maps} == pairs and len(maps) == len(pairs)
    checks = 0
    for mask in range(1 << n):
        k = mask.bit_count()
        images = [move(mask, p) for p in maps]
        for sites in combinations(range(n), 2):
            seen = Counter(observation(image, sites) for image in images)
            for v in range(4):
                assert seen[v]*comb(n, k) == len(maps)*slice_counts(n, k, sites, v)
                checks += 1
    return len(pairs)**2, checks


def native_controls():
    # Two disjoint signed original rows and three parts of two sites.
    # The full conditional factors over the two native row fibers at either anchor.
    t = F(1, 1 << 256)
    maps = field_maps(2, 0b11)
    masks = list(product(range(4), repeat=3))
    center = (1, 2, 3)
    for decorated in (False, True):
        factors = {bits: clause_weight(bits, t, decorated) for bits in product(range(2), repeat=3)}
        weights = {}
        for mask in masks:
            raw = tuple(v ^ m for v, m in zip(center, mask))
            terms = [tuple(((y >> i) & 1) ^ (j == i) for j, y in enumerate(raw)) for i in range(2)]
            weights[mask] = prod(factors[bits] for bits in terms)
        total = sum(weights.values())
        averaged = Counter()
        for perms in product(maps, repeat=3):
            for mask, w in weights.items():
                averaged[tuple(move(y, p) for y, p in zip(mask, perms))] += w
        order = len(maps)**3
        assert sum(averaged.values()) == order*total
        assert all(averaged[mask] >= w for mask, w in weights.items())
        # Conditional native completion cancels exactly in the full reverse moment.
        moment = sum(w*w/averaged[mask] for mask, w in weights.items())*order/total
        assert 1 < moment <= order
    return 2*len(masks), 2*len(masks)*len(maps)**3


if __name__ == "__main__":
    totals = [functional_controls(n) for n in (2, 4, 8, 16)]
    print("One-part, six-site and nine-site marginal atoms, three-part draws:", tuple(map(sum, zip(*totals))))
    fields = [field_controls(n, modulus) for n, modulus in ((2, 0b11), (4, 0b111), (8, 0b1011))]
    print("Ordered pair transports and arbitrary-count marginal atoms:", tuple(map(sum, zip(*fields))))
    print("Bare/decorated native mask weights and transported weights:", native_controls())
