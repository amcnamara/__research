"""Exact checks of core-plane rounding, local repair, and an optimal spread-out Gram."""

from fractions import Fraction as F
from itertools import combinations, product
from math import asin, pi

from gram_selected_nae_pairs import certificate_vectors, motif


def word_loss(rows, signs):
    return sum(len({signs[abs(x) - 1] * (1 if x > 0 else -1) for x in row}) == 1
               for row in rows)


def check_rays_and_repair():
    rows = motif()
    vectors = certificate_vectors(rows)
    generic = hits = misses = repairs = 0
    for h in product(range(-4, 5), repeat=3):
        values = [sum(a * b for a, b in zip(h, v)) for v in vectors]
        if 0 in values:
            continue
        generic += 1
        signs = [1 if x > 0 else -1 for x in values]
        native = word_loss(rows, signs)
        assert word_loss(rows[3:], signs) == 0 and native in (0, 1)
        if not h[2]:
            assert native == 0
        hits += native == 0
        misses += native == 1
        before = list(signs)
        for primary in rows[:3]:
            if word_loss([primary], signs):
                z = primary[2]
                signs[z - 1] *= -1
                for helper in rows[3:]:
                    if helper[1] == -z and word_loss([helper], signs):
                        signs[helper[2] - 1] *= -1
        assert word_loss(rows, signs) == 0
        assert sum(a != b for a, b in zip(before, signs)) <= 7 * native
        repairs += native
    assert hits and misses
    return generic, repairs


def make_spread(block_count):
    n = 1 + 2 * block_count
    a = (F(1),) + (F(0),) * (n - 1)
    blocks = []
    for r in range(block_count):
        b = [-x / 2 for x in a]
        c = list(b)
        b[1 + 2 * r] = 1
        c[1 + 2 * r] = -1
        core = [a, tuple(b), tuple(c)]
        block = list(core)
        for i, j in ((0, 1), (1, 2), (2, 0)):
            z = [-(x + y) / 4 for x, y in zip(core[i], core[j])]
            z[2 + 2 * r] = 1
            block.append(tuple(z))
        for e, (i, j) in enumerate(((0, 1), (1, 2), (2, 0))):
            for index in (i, j):
                w = tuple(F(2, 3) * (y - x) for x, y in zip(core[index], block[3 + e]))
                block.extend([w] * 3)
        a = core[2]
        blocks.append(block)
    metric = [1] + [F(3, 4), F(15, 16)] * block_count
    return blocks, metric


def check_spread(block_count=6):
    blocks, metric = make_spread(block_count)
    rows = motif()
    count = 0
    norm_sq = 0
    for r, block in enumerate(blocks):
        for s, other in enumerate(blocks):
            for i, u in enumerate(block):
                for j, v in enumerate(other):
                    # Skip guaranteed zeros before doing exact products.
                    value = sum(a * b * c for a, b, c in zip(u, v, metric) if a and b)
                    norm_sq += value * value
                    if r == s and i == j:
                        assert value == 1
                    if r != s:
                        assert abs(value) <= F(1, 2) ** (abs(r - s) - 1)
                    count += 1
        for row in rows:
            def corr(pair):
                i, j = pair
                vc = block[abs(i) - 1]
                vd = block[abs(j) - 1]
                return (1 if i * j > 0 else -1) * sum(
                    a * b * c for a, b, c in zip(vc, vd, metric))
            values = sorted(corr(pair) for pair in combinations(row, 2))
            assert values == ([-F(3, 4), -F(3, 4), F(1, 8)] if row[1] < 0
                              else [-F(1, 2), -F(1, 8), -F(1, 8)])
    assert norm_sq <= 2112 * block_count
    return count, norm_sq


def check_obstruction_and_scale():
    # In the pair, the primary matching the equal cores has z signs + and -.
    pairs = 0
    for cores in product((-1, 1), repeat=3):
        if len(set(cores)) == 1:
            continue
        same = [(a, b) for a, b in combinations(cores, 2) if a == b]
        assert len(same) == 1
        assert sum(same[0][0] == z for z in (1, -1)) == 1
        pairs += 1
    # Square the comparison |q.h| > 1/4 in the largest-coordinate plane.
    assert F(15, 16) / 3 > F(1, 16)
    assert 2 * F(1, 4) + F(1, 2) == 1  # intermediate bridge core has norm one
    p = .5 - 3 * asin(1 / 8) / pi
    assert .38 < p < .381
    # For k >= 100, n < 24k, 65k < N <= 70k, m=42k. Crude dyadic
    # comparisons preserve an exponential margin in both physical terms.
    assert F(102, 100) ** 16 < 2 and (1 + F(1, 2 ** 768)) ** 16 < 2
    assert F(70 + (42 + 70 + 24), 16) < 65
    assert 24 + F(70 + 42, 16) < F(767, 4)
    return pairs, p


if __name__ == "__main__":
    generic, repairs = check_rays_and_repair()
    entries, norm_sq = check_spread()
    cases, p = check_obstruction_and_scale()
    print(f"{generic} generic rational directions, including {repairs} one-primary repairs.")
    print(f"{entries} optimal Gram entries and distance bounds on six joined blocks; "
          f"squared norm with duplicated boundary cores = {float(norm_sq):.4f}.")
    print(f"All {cases} mixed core signs in the opposing pair; mean raw loss per block {p:.9f}.")
