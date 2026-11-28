"""Check adaptive edge-query optima against independently counted forest balls."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, log2

from sampler_local_views import mgg_edges


def component_sizes(n, forest):
    groups = [{v} for v in range(n)]
    for u, v in forest:
        left = next(group for group in groups if u in group)
        right = next(group for group in groups if v in group)
        if left is right:
            return None
        left.update(right)
        groups.remove(right)
    return tuple(sorted(map(len, groups)))


@cache
def forest_capture(sizes, radius):
    best = 0
    for offsets in product(*(range(m // 2 + 1) for m in sizes)):
        counts = [1] + [0] * radius
        for m, a in zip(sizes, offsets):
            updated = [0] * (radius + 1)
            for distance, count in enumerate(counts):
                for extra in (a, m - a):
                    if distance + extra <= radius:
                        updated[distance + extra] += count
            counts = updated
        best = max(best, sum(counts))
    return Fraction(2 * best, 1 << len(sizes))


def binomial_cdf(k, d):
    return Fraction(sum(comb(k, i) for i in range(min(k, d) + 1)), 2**k)


def check_graph(n, edges):
    # Quotient only by global complementation. The tree search sees individual
    # candidate signs and edge answers, with no component representation.
    gauges = list(range(0, 1 << n, 2))
    full = (1 << len(gauges)) - 1
    answer_masks = [
        sum(1 << i for i, h in enumerate(gauges) if ((h >> u) ^ (h >> v)) & 1)
        for u, v in edges
    ]
    partitions = [
        {sizes for f in combinations(edges, r) if (sizes := component_sizes(n, f)) is not None}
        for r in range(n)
    ]
    checks = 0
    for radius in range((n + 1) // 2):
        balls = [sum(1 << i for i, h in enumerate(gauges)
                     if min((h ^ x).bit_count(), n - (h ^ x).bit_count()) <= radius)
                 for x in gauges]

        @cache
        def adaptive(candidates, remaining):
            best = max((candidates & ball).bit_count() for ball in balls)
            if remaining and best < candidates.bit_count():
                for answers in answer_masks:
                    yes = candidates & answers
                    if yes and yes != candidates:
                        value = adaptive(yes, remaining - 1) + adaptive(candidates ^ yes, remaining - 1)
                        best = max(best, value)
            return best

        for rank, shapes in enumerate(partitions):
            k = n - rank
            opt = max(forest_capture(shape, radius) for shape in shapes)
            assert opt == Fraction(adaptive(full, rank), len(gauges))
            tree = binomial_cdf(k - 1, radius) + binomial_cdf(k - 1, radius - rank - 1)
            assert tree <= opt <= min(1, 2 * binomial_cdf(k, radius))
            assert opt <= 2 * tree
            checks += 1
    return checks


if __name__ == "__main__":
    cases = 0
    for n in range(3, 8):
        cycle = [(i, (i + 1) % n) for i in range(n)]
        cases += check_graph(n, cycle)
        if n >= 5:
            cases += check_graph(n, cycle + [(0, 2), (1, 3)])
    torus = sorted({tuple(sorted(e)) for e in mgg_edges(2)})
    cases += check_graph(4, torus)
    assert forest_capture((2, 2), 1) == 1
    d = 4096 // 64
    moment_bound = 1 / (8 * binomial_cdf(256, d))
    assert moment_bound > 2**48
    print(f"Verified {cases} optimal adaptive-query probabilities against independent forest counts.")
    print(f"4096-site expander, rank 3840: physical moment lower bound exceeds 2^{log2(moment_bound):.4f}.")
    print(f"3967 connected-tree queries give phase-hit probability {float(binomial_cdf(128, d)):.9f}.")
