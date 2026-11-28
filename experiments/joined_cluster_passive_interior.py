"""Conditional defect rates after one cluster sweep and in the physical interior."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from random import Random

from joined_expander_cluster_orientation import recolor_from_constant
from sampler_local_views import adjacency_and_reference, greedy_colors, joined_edges


def check_cluster_defects():
    count = 0
    triangle = [(0, 1), (1, 2), (2, 0)]
    graphs = [(6, triangle + [(u + 3, v + 3) for u, v in triangle] + [(0, 3), (1, 4)]),
              (8, joined_edges(2))]
    for n, edges in graphs:
        neighbors, _ = adjacency_and_reference(n, edges, [0] * len(edges))
        for t in (Fraction(1, 8), Fraction(2, 5), Fraction(3, 4)):
            law = recolor_from_constant(n, edges, t)
            for v, row in enumerate(neighbors):
                for word in range(1 << n):
                    common = (word >> v) & 1
                    if not all(((word >> u) & 1) == common for u in row):
                        continue
                    defect = word ^ (1 << v)
                    assert 2 * law[defect] <= t**len(row) * (law[word] + law[defect])
                    count += 1
    return count


def local_star_weights(neighbors, orientation, center, penalty):
    # Five selectors on a cycle control a center pin and the two padded
    # equalities on each incident edge. Integrate all five rewards. Vary a
    # bounded joint bridge perturbation across gates, selectors and the center.
    clauses = []
    for other, reverse in zip(neighbors, orientation):
        u, v = (other, center) if reverse else (center, other)
        clauses.extend(((1 - u, v), (u, 1 - v)))
    summed = defaultdict(Fraction)
    for selectors in product((0, 1), repeat=5):
        active = sum(selectors)
        if active < 3:
            continue
        walls = sum(s != selectors[i-1] for i, s in enumerate(selectors))
        reward = 2**active * (1 + penalty)**(5 - active)
        outer = reward * penalty**(8 * walls + (center and not selectors[0]))
        for gates in product((0, 1), repeat=4):
            violations = 0
            for selector, (u, v), gate in zip(selectors[1:], clauses, gates):
                violations += (gate != (selector and not u)) + (gate and not v)
            code = sum((i + 1) * value for i, value in enumerate(selectors + gates))
            bridge = 1 + Fraction((code + 3 * center) % 5, 256)
            summed[gates, active == 5] += outer * penalty**violations * bridge
    for gates in product((0, 1), repeat=4):
        good = summed[gates, True]
        bad = summed[gates, False]
        assert 396 * bad <= 5 * (bad + good)
    return sum(summed.values())


def check_local_compiler():
    penalty = Fraction(1, 32)
    t = 2 * penalty / (1 + penalty**2)
    count = 0
    for neighbors, orientation in product(product((0, 1), repeat=2), repeat=2):
        zero, one = [local_star_weights(neighbors, orientation, center, penalty)
                     for center in (0, 1)]
        ideal_odds = t**(2 - 2 * sum(neighbors))
        assert 2 * ideal_odds * zero <= 3 * one
        assert 2 * one <= 3 * ideal_odds * zero
        count += 1
    return count


def check_star_groups():
    rng = Random(84226)
    words = 0
    for side in (8, 16, 32):
        n = 2 * side**2
        edges = joined_edges(side)
        adj, _ = adjacency_and_reference(n, edges, [0] * len(edges))
        unmatched = [v for v in range(n) if (v % (n // 2)) % 64 != 0]
        eligible = set(unmatched)
        induced = [[u for u in row if u in eligible] if v in eligible else []
                   for v, row in enumerate(adj)]
        colors = greedy_colors(induced, range(n))
        groups = defaultdict(list)
        for v in unmatched:
            assert 4 <= len(adj[v]) <= 8
            groups[colors[v]].append(v)
        assert len(groups) <= 9 and len(unmatched) * 64 == 63 * n
        for group in groups.values():
            centers = set(group)
            for v in group:
                assert centers.isdisjoint(adj[v])
        for _ in range(24):
            flipped = set(rng.sample(range(n), rng.randrange(n//512 + 1)))
            disagreements = sum((u in flipped) != (v in flipped) for u, v in edges)
            good = {v for v, row in enumerate(adj) if len({u in flipped for u in row}) == 1}
            assert disagreements <= Fraction(n, 32)
            assert len(good) >= n - 2 * disagreements
            assert max(len(good.intersection(group)) for group in groups.values()) * 10 >= n
            words += 1
    return words


def check_constants():
    assert Fraction(101, 100)**31 * Fraction(396, 377) < Fraction(3, 2)
    assert Fraction(40501, 40000)**16 < 2
    assert Fraction(95, 32) - 2 > Fraction(1, 2)
    # Extremal mgf exponents for the four binomial tails in units of g*t^d.
    upper = lambda mean, delta: mean * delta**2 / (2 + delta)
    lower = lambda mean, delta: mean * delta**2 / 2
    exponents = (upper(Fraction(1, 2), Fraction(1, 8)),
                 lower(Fraction(5, 8), Fraction(1, 10)),
                 upper(Fraction(3, 2), Fraction(1, 3)),
                 lower(3, Fraction(1, 3)))
    assert min(exponents) == Fraction(1, 320)
    penalty = Fraction(1, 2**96)
    for d in range(4, 10):
        tau = (2 * penalty / (1 + penalty**2))**d
        assert 2 * tau / (3 + 2 * tau) >= 5 * tau / 8
        assert penalty / 2 >= 3 * (2 * penalty)**d


if __name__ == "__main__":
    print(f"Checked {check_cluster_defects():,} exact conditional one-sweep defect bounds.")
    print(f"Checked {check_local_compiler()} local compiler odds and 512 fixed-gate selector bounds.")
    print(f"Checked separated groups and monochromatic stars on {check_star_groups()} indexed words.")
    check_constants()
    print("Verified the bridge, selector, passive and concentration constants by rational arithmetic.")
