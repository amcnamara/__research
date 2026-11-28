"""One full-graph cluster sweep and the opposite-region word."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

from regional_dynamics_barrier import cut, heat_bath
from sampler_local_views import joined_edges, mgg_edges


def bond_patterns(edges, t):
    # Parallel bonds have the same connectivity effect. The bundle closes
    # precisely when every one of its independent bonds closes.
    bundles = Counter(tuple(sorted(edge)) for edge in edges)
    items = [(edge, t**count) for edge, count in bundles.items()]
    for retained in product((False, True), repeat=len(items)):
        opened = []
        mass = Fraction(1)
        for flag, (edge, closed) in zip(retained, items):
            mass *= 1 - closed if flag else closed
            if flag:
                opened.append(edge)
        yield opened, mass


def component_masks(n, edges):
    groups = [1 << i for i in range(n)]
    for u, v in edges:
        left = next(group for group in groups if group >> u & 1)
        right = next(group for group in groups if group >> v & 1)
        if left != right:
            groups.remove(left)
            groups.remove(right)
            groups.append(left | right)
    return groups


def recolor_from_constant(n, edges, t):
    law = [Fraction(0)] * (1 << n)
    for opened, mass in bond_patterns(edges, t):
        groups = component_masks(n, opened)
        words = [0]
        for group in groups:
            words += [word | group for word in words]
        for word in words:
            law[word] += mass / len(words)
    assert sum(law) == 1
    return law


def one_color_probability(n, edges, t):
    return sum(mass / 2**len(component_masks(n, opened))
               for opened, mass in bond_patterns(edges, t))


def check_graph(region_size, interior, matching, t):
    m = region_size
    n = 2 * m
    edges = interior + [(u + m, v + m) for u, v in interior] + matching
    law = recolor_from_constant(n, edges, t)
    for word, mass in enumerate(law):
        same = [(u, v) for u, v in edges if not ((word >> u) ^ (word >> v)) & 1]
        cut = len(edges) - len(same)
        components = len(component_masks(n, same))
        assert mass == t**cut * one_color_probability(n, same, t)
        assert mass >= t**cut * (1 - t/2)**(n - components) / 2**components
        assert components <= cut + 1
    mixed = ((1 << m) - 1) << m
    factor = one_color_probability(m, interior, t)
    assert law[mixed] == t**len(matching) * factor**2
    assert (1 - t/2)**(m - 1) / 2 <= factor <= Fraction(1, 2)
    if len(interior) == m - 1:
        assert factor == (1 - t/2)**(m - 1) / 2
    return len(law)


def check_physical_bounds():
    overhead = Fraction(40501, 40000)
    assert overhead**2048 < 2**37
    assert overhead**32 * (1 + Fraction(1, 2**42))**2 < 2
    assert overhead**32 * (1 + Fraction(1, 2**96)) < 2
    assert 1 - Fraction(2048, 2**96) > Fraction(1, 2)
    assert Fraction(95, 64) - Fraction(37, 32) - Fraction(1, 1024) > Fraction(5, 16)
    assert Fraction(9, 10) * Fraction(127, 128) > Fraction(7, 8)
    assert (Fraction(94 * 15, 1024) - Fraction(37, 32) -
            Fraction(10, 128) - Fraction(1, 1024) > Fraction(1, 8))
    rng = Random(87419)
    count = 0
    for side in (8, 16, 32, 64):
        m = side**2
        edges = joined_edges(side)
        reference = set(range(m, 2*m))
        checkerboard = {v for v in range(2*m) if sum(divmod(v % m, side)) % 2}
        assert len(checkerboard) == m
        assert sum((u in checkerboard) != (v in checkerboard) for u, v in edges) == 4 * m
        for _ in range(24):
            radius = rng.randrange(m//128 + 1)
            word = reference.symmetric_difference(rng.sample(range(2*m), radius))
            cut = sum((u in word) != (v in word) for u, v in edges)
            assert 1024 * cut >= 15 * m and cut <= len(word)
            count += 1
    return count


def check_checkerboard_witness():
    n = 8
    edges = joined_edges(2)
    word = sum(1 << v for v in range(n) if sum(divmod(v % 4, 2)) % 2)
    assert word.bit_count() == n//2 and cut(word, edges) == 2*n
    penalty = Fraction(1, 2**96)
    t = 2 * penalty / (1 + penalty**2)
    energies = [cut(x, edges) for x in range(1 << n)]
    weights = [t**energy for energy in energies]
    sweep = recolor_from_constant(n, edges, t)
    assert all(q <= w for q, w in zip(sweep, weights))
    for block in ((0, 4), (1, 2), (5, 7)):
        sweep = heat_bath(sweep, weights, block)
        assert all(q <= w for q, w in zip(sweep, weights))
    selectors = (1 + isqrt(n + 2 * len(edges) - 1))**2
    passive = [penalty**x.bit_count() for x in range(1 << n)]
    ideal = [a + ((1 + penalty) / 2)**selectors * b for a, b in zip(weights, passive)]
    atom = ideal[word] / sum(ideal)
    assert atom**2 / sweep[word] >= Fraction(2**(61*n), 25)
    assert atom**2 / (passive[word] / sum(passive)) < Fraction(4, 2**(47*n))


if __name__ == "__main__":
    total = 0
    triangle = [(0, 1), (1, 2), (0, 2)]
    for odds in (Fraction(1, 8), Fraction(2, 5), Fraction(3, 4)):
        for inside in (triangle, triangle[:2]):
            total += check_graph(3, inside, [(0, 3), (1, 4)], odds)
        total += check_graph(4, mgg_edges(2), [(0, 4)], odds)
    print(f"Checked all {total:,} source-word masses and nine regional factorizations.")
    print(f"Checked both fixed-strength exponents and {check_physical_bounds()} neighborhoods on the indexed family.")
    check_checkerboard_witness()
    print("Checked the checkerboard counts, four active kernels and passive-sector comparison.")
