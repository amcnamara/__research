"""Exact controls for choosing equality planes with jointly uniform marginals."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def between(x, y, z):
    return y != z and x in (y, z)


def check_plane_menus():
    words = list(product((0, 1), repeat=3))
    normals = [w for w in words if sum(w) >= 2]
    for first, second in combinations(normals, 2):
        for word in words:
            accepted = any(sum(a * b for a, b in zip(normal, word)) % 2 for normal in (first, second))
            if max(sum(first), sum(second)) == 2:
                assert accepted == (len(set(word)) > 1)
            else:
                pair = min((first, second), key=sum)
                u, v = (word[i] for i in range(3) if pair[i])
                guard = word[pair.index(0)]
                assert accepted == bool(guard or u != v)
                raw_clauses = ((u, v, guard), (1 - u, 1 - v, guard))
                raw_failures = sum(not any(clause) for clause in raw_clauses)
                assert 2 * (not accepted) == 2 * raw_failures
    for guards in words:
        costs = [sum(not guard and aux[i] == aux[(i + 1) % 3] for i, guard in enumerate(guards))
                 for aux in words]
        assert min(costs) == (not any(guards))
    print("48 two-plane union rows and 8 guarded triangle minima checked")


def components(rows, choices):
    groups = list(range(4))
    for (x, y, z), choice in zip(rows, choices):
        source, target = groups[x], groups[(y, z)[choice]]
        groups = [target if group == source else group for group in groups]
    return groups


def check_plane_choices():
    vertices = range(4)
    triples = [(x, y, z) for x in vertices for y, z in combinations(vertices, 2) if x not in (y, z)]
    colorings = list(product(vertices, repeat=4))
    systems = choices_checked = impossible = 0
    for size in range(4):
        for rows in combinations(triples, size):
            permitted = set()
            for colors in colorings:
                if all(between(colors[x], colors[y], colors[z]) for x, y, z in rows):
                    permitted.add(tuple(int(colors[x] == colors[z]) for x, y, z in rows))
            systems += 1
            impossible += not permitted
            for choices in product((0, 1), repeat=size):
                groups = components(rows, choices)
                feasible = all(groups[x] != groups[(z, y)[c]] for (x, y, z), c in zip(rows, choices))
                assert feasible == (choices in permitted)
                if feasible:
                    for row in rows:
                        counts = Counter(tuple(bits[groups[v]] for v in row)
                                         for bits in product((0, 1), repeat=4))
                        assert sorted(counts.values()) == [4] * 4
                choices_checked += 1
    assert 0 < impossible < systems
    print(f"{systems} systems and {choices_checked} plane choices checked, {impossible} infeasible systems")


def check_gadgets():
    colors = range(6)  # Palette 0, 1, 2 and up to three further colors on the triangle.
    for x, y in product(colors, repeat=2):
        eq_cost = min(int(not between(x, y, z)) + int(not between(y, x, z)) for z in colors)
        diff_cost = min(int(not between(z, x, y)) for z in colors)
        assert eq_cost == (x != y) and diff_cost == (x == y)

    domain_cost = {
        w: min(int(not between(b, 0, 1)) + int(not between(w, b, 2)) for b in colors)
        for w in colors
    }
    assert all(domain_cost[w] == (w >= 3) for w in colors)
    for literals in product((0, 1), repeat=3):
        def triangle_cost(aux):
            within = sum(x == y for x, y in combinations(aux, 2))
            links = sum(x == y for x, y in zip(aux, literals))
            return sum(domain_cost[w] for w in aux) + within + links

        assert min(map(triangle_cost, product(colors, repeat=3))) == (len(set(literals)) == 1)
    print("36 equality/disequality minima, 6 palette-domain costs and 8 NAE minima checked")


def check_signature_rounding():
    # Mix the ideal equality 0=1 with independent fair bits, using integer masses.
    masses = {word: 1 + 30 * (word[0] == word[1]) for word in product((0, 1), repeat=4)}
    total = sum(masses.values())
    checks = 0
    for row, choice in [((0, 1, 2), 0), ((1, 3, 0), 1)]:
        local = Counter()
        for word, mass in masses.items():
            local[tuple(word[i] for i in row)] += mass
        tv = sum(abs(Fraction(local[t], total) - Fraction(t[0] == t[1 + choice], 4))
                 for t in product((0, 1), repeat=3)) / 2
        assert tv == Fraction(1, 32)
        for k in range(1, 5):
            failed = sum(prod(local[t] for t in trials) for trials in product(local, repeat=k)
                         if not between(*zip(*trials)))
            assert Fraction(failed, total**k) <= Fraction(1, 2**k) + k * tv
            checks += 1
    print(f"{checks} signature bounds checked for a correlated four-bit law at TV 1/32")


if __name__ == "__main__":
    check_plane_menus()
    check_plane_choices()
    check_gadgets()
    check_signature_rounding()
