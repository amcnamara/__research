"""Unsigned folded channels, finite copy-index exclusion and component cut budgets."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_unequal_pivot_stars_from_folded_queries import character, flip_masks, fold


def unsigned_kernel(projection, numerator, denominator):
    width = len(projection)
    domain = (1 << width)-1
    shifts = Counter()
    for f in range(1 << (max(projection)+1)):
        shifts.update(dict(flip_masks(f, projection, numerator, denominator)))
    matrix = Counter()
    for mask, weight in shifts.items():
        for g in range(1 << width):
            matrix[fold(g, domain)[0], fold(g ^ mask, domain)[0]] += weight
    return shifts, matrix


def channel_checks(rng):
    modes = rays = 0
    for projection in ((0, 0, 1), (0, 0, 1, 1), (0, 1, 0, 0), tuple((v >> 1) & 1 for v in range(1, 8))):
        n = 1 << len(projection)
        for num, den in ((1, 2), (1, 4), (3, 16), (1, 32)):
            shifts, weights = unsigned_kernel(projection, num, den)
            for subset in range(n):
                eigenvalue = F(sum(character(subset, z)*w for z, w in shifts.items()), shifts.total())
                predicted = F(1)
                for bit in set(projection):
                    count = sum((subset >> j) & 1 for j, b in enumerate(projection) if b == bit)
                    predicted *= ((-1)**count+(1-2*F(num, den))**count)/2
                assert eigenvalue == predicted
                if subset.bit_count() % 2 == 0:
                    assert eigenvalue >= 0
                else:
                    assert eigenvalue <= 0
                modes += 1
            names = n//2
            words = (product((-1, 1), repeat=names) if names <= 8
                     else (tuple(rng.randrange(-2, 3) for _ in range(names)) for _ in range(100)))
            for word in words:
                quadratic = F(sum(w*word[u]*word[v] for (u, v), w in weights.items()), weights.total())
                assert quadratic >= F(sum(word), names)**2
                rays += 1
    return modes, rays


def copy_checks(rng):
    _, kernel = unsigned_kernel((0, 0, 1, 1), 1, 4)
    proper = {(u, v): w for (u, v), w in kernel.items() if u != v}
    total = sum(proper.values())
    removed = 1-F(total, kernel.total())
    names = 8
    cases = 0
    for copies, colors in product((2, 4, 6), (2, 3, 4)):
        for trial in range(28):
            palette = [[rng.randrange(colors) for _ in range(copies)] for _ in range(names)]
            if trial == 0:
                palette = [[j % colors for j in range(copies)] for _ in range(names)]
            same = cross_index = diagonal = 0
            for (u, v), w in proper.items():
                for i, j in product(range(copies), repeat=2):
                    hit = int(palette[u][i] == palette[v][j])
                    same += w*hit
                    if i == j:
                        diagonal += w*hit
                    else:
                        cross_index += w*hit
            with_replacement = F(same, total*copies**2)
            withheld = F(diagonal, total*copies)
            measured = F(cross_index, total*copies*(copies-1))
            assert measured == (copies*with_replacement-withheld)/(copies-1)
            assert measured >= (copies*(F(1, colors)-removed)/(1-removed)-1)/(copies-1)
            if trial == 0 and copies % colors == 0:
                assert measured == (F(copies, colors)-1)/(copies-1)
            cases += 1
    return cases


def budgets():
    eta = F(1, 2**25)
    for k in (60, 64, 120, 1024, 2**30):
        base = F(1, k-1)
        trimmed = (base+F(k, k-1)*eta/(1-eta)+eta)/(1-eta)
        final = trimmed + 4*eta/60 + 12*eta/2**62 + eta + 18*eta
        assert final <= base+22*eta
        # This indexed coloring is present at every old edge with an ordered distinct injection.
        assert F(2*(k//2)*(k-k//2), k*(k-1)) == (1+base)/2
        for colors in (2, 3, 5, 60, 257):
            target = (F(k, colors)-1)/(k-1)
            retained = (F(1, colors)-eta)/(1-eta)
            injected = (k*retained-1)/(k-1)
            survived = (injected-eta)/(1-eta)-4*eta/60-12*eta/2**62-19*eta
            assert survived >= target-22*eta
    k = 60
    mass = F(1, k-1)+22*eta
    assert mass < F(17, 1000)
    return float((1+mass)/2), float(mass)


if __name__ == "__main__":
    modes, rays = channel_checks(Random(356310))
    print(f"{modes:,} literal eigenvalues and {rays:,} unsigned colorings or real marks")
    print(f"{copy_checks(Random(630133))} direct colored injections; K=60 cut and bipartite mass bounds {budgets()}")
