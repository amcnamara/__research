"""Exact local controls for deterministic improvement on regular bipartite signed OR."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random


def walsh(values):
    table = list(values)
    stride = 1
    while stride < len(table):
        for base in range(0, len(table), 2 * stride):
            for low in range(base, base + stride):
                high = low + stride
                a, b = table[low], table[high]
                table[low], table[high] = a + b, a - b
        stride *= 2
    return table


def check_coefficients():
    count = 0
    for degree in range(2, 15):
        table = walsh(abs(degree - 2 * word.bit_count()) for word in range(1 << degree))
        n = degree - 2
        for mask, actual in enumerate(table[1:], 1):
            size = mask.bit_count()
            if size % 2:
                assert actual == 0
            else:
                j = (size - 2) // 2
                numerator = 4 * comb(n, n // 2) * (-1) ** j * comb(n // 2, j)
                assert actual and actual * comb(n, 2 * j) == numerator
            count += 1
    return count


# An edge is a left index, the left bit activating the clause, and the
# demanded right bit when active.
def local_best(row, word):
    counts = [0, 0]
    for site, active, demand in row:
        if (word >> site) & 1 == active:
            counts[demand] += 1
    return min(counts)


def literal_loss(rows, word):
    return sum(local_best(row, word) for row in rows)


@cache
def mean_units(degree, fixed0, fixed1, free0, free1):
    total = sum(comb(free0, a) * comb(free1, b) * min(fixed0 + a, fixed1 + b)
                for a in range(free0 + 1) for b in range(free1 + 1))
    return total << (degree - free0 - free1)


def conditional(row, pins):
    fixed, free = [0, 0], [0, 0]
    for site, active, demand in row:
        if site not in pins:
            free[demand] += 1
        elif pins[site] == active:
            fixed[demand] += 1
    return mean_units(len(row), *fixed, *free)


def right_bits(rows, left):
    bits = []
    for row in rows:
        counts = [0, 0]
        for site, active, demand in row:
            if left[site] == active:
                counts[demand] += 1
        bits.append(int(counts[1] > counts[0]))
    return bits


def regular_round(rows):
    m, degree = len(rows), len(rows[0])
    scopes = [{site for site, _, _ in row} for row in rows]
    incidences = Counter(site for scope in scopes for site in scope)
    assert all(len(scope) == degree for scope in scopes)
    assert len(incidences) == m and set(incidences.values()) == {degree}
    neighbors = [{w for w in range(m) if scope & scopes[w]} for scope in scopes]
    balanced = {w for w, row in enumerate(rows) if abs(degree - 2 * sum(e[2] for e in row)) <= 1}
    clean = {v for v in range(m) if neighbors[v] <= balanced}
    delta = degree * (degree - 1)
    fair = sum(conditional(row, {}) for row in rows)
    g_units = degree * ((1 << (degree - 1)) - comb(degree - 1, (degree - 1) // 2)) // 2
    assert fair <= m * g_units - (m - len(balanced))
    pins = {}
    selected = 0
    combined_saving = 0
    while clean:
        v = min(clean)
        for w in neighbors[v]:
            clean.difference_update(neighbors[w])
        patch = sorted(scopes[v])
        affected = [rows[w] for w in sorted(neighbors[v])]
        assert all(site not in pins for row in affected for site, _, _ in row)
        before = sum(conditional(row, {}) for row in affected)
        choices = []
        for bits in product(range(2), repeat=degree):
            local_pins = dict(zip(patch, bits))
            choices.append((sum(conditional(row, local_pins) for row in affected), bits))
        after, best_bits = min(choices)
        assert sum(value for value, _ in choices) == before << degree
        assert after <= before - 1
        pins.update(zip(patch, best_bits))
        selected += 1
        combined_saving += before - after
    budget = sum(conditional(row, pins) for row in rows)
    assert budget == fair - combined_saving
    assert (m * g_units - budget) * (1 + delta ** 2) >= m
    for site in sorted(incidences.keys() - pins.keys()):
        options = []
        for bit in (0, 1):
            pins[site] = bit
            options.append(sum(conditional(row, pins) for row in rows))
        assert sum(options) == 2 * budget
        pins[site] = int(options[1] < options[0])
        budget = min(options)
    right = right_bits(rows, pins)
    score = sum(pins[site] == active and right[w] != demand
                for w, row in enumerate(rows) for site, active, demand in row)
    assert score << degree == budget
    return selected, score


def make_row(sites, p, demands):
    # Bit coding for products of signs with 0 representing +1.
    return [(site, int(a == b), b) for site, a, b in zip(sites, p, demands)]


def aligned(sites, polarity, word):
    return len({a ^ ((word >> site) & 1) for site, a in zip(sites, polarity)}) == 1


def check_cubic():
    sites = tuple(range(3))
    balanced = [b for b in product(range(2), repeat=3) if 1 <= sum(b) <= 2]
    stars = 0
    for p, signs in product(product(range(2), repeat=3), balanced):
        row = make_row(sites, p, signs)
        assert abs(walsh(local_best(row, word) for word in range(8))[7]) == 1
        stars += 1
    faces = [tuple(i for i in range(4) if i != j) for j in range(4)]
    gauges = [(0, a, b) for a, b in product(range(2), repeat=2)]
    profile = next(ps for ps in product(gauges, repeat=4)
                   if all(sum(aligned(s, p, x) for s, p in zip(faces, ps)) == 1
                          for x in range(16)))
    frames = 0
    for signs in product(balanced, repeat=4):
        rows = [make_row(s, p, b) for s, p, b in zip(faces, profile, signs)]
        coefficients = walsh(literal_loss(rows, x) for x in range(16))
        assert all(abs(coefficients[15 ^ (1 << j)]) == 2 for j in range(4))
        frames += 1
    # Every orientation of K3,3 has a center-aligned conditional excess.
    duplicates = 0
    for ps in product(gauges, repeat=3):
        target = sum(bit << i for i, bit in enumerate(ps[0]))
        assert sum(aligned(sites, p, target) for p in ps) >= 1
        assert sum(aligned(sites, p, x) for p in ps for x in range(8)) == 6
        duplicates += 1
    return stars, frames, duplicates


def check_four_regular():
    sites = tuple(range(4))
    scopes = [sites]
    polarity = [(0,) * 4]
    for idx, pair in enumerate(combinations(sites, 2)):
        scopes.append(pair + tuple(4 + j for j in range(3) if j != idx % 3))
        polarity.append((0, 1, 0, 0))
    rows = [make_row(s, p, (0, 0, 1, 1)) for s, p in zip(scopes, polarity)]
    aligned_count = [sum(aligned(s, p, x) for s, p in zip(scopes, polarity))
                     for x in range(128)]
    assert Fraction(sum(aligned_count[::16]), 8) - Fraction(sum(aligned_count), 128) == Fraction(1, 8)
    for nibble in range(16):
        pins = {i: (nibble >> i) & 1 for i in sites}
        direct = sum(literal_loss(rows, x) for x in range(nibble, 128, 16))
        assert direct * 2 == sum(conditional(row, pins) for row in rows)
    return regular_round(rows)


def check_cycles():
    count = 0
    for size in (2, 3):
        for signs in product(range(4), repeat=2 * size):
            rows = [[((v + j) % size, signs[2 * v + j] & 1, signs[2 * v + j] >> 1)
                     for j in range(2)] for v in range(size)]
            # Use the diagonal perfect matching.
            left = {v: 1 - rows[v][0][1] for v in range(size)}
            right = right_bits(rows, left)
            assert all(left[site] != active or right[v] == demand for v, row in enumerate(rows)
                       for site, active, demand in row)
            count += 1
    return count


def check_regular_graphs():
    rng = Random(19008)
    runs = patches = 0
    for degree in range(3, 11):
        m = 6 * degree
        for unbalanced in (0, 1, m):
            rows = []
            for v in range(m):
                sites = [(v + j) % m for j in range(degree)]
                demands = [int(j < degree // 2) for j in range(degree)]
                if v < unbalanced:
                    demands = [0] * degree
                rng.shuffle(demands)
                rows.append([(site, rng.randrange(2), b) for site, b in zip(sites, demands)])
            chosen, _ = regular_round(rows)
            if not unbalanced:
                assert chosen >= 2
            patches += chosen
            runs += 1
    return runs, patches


if __name__ == '__main__':
    print('Nonconstant Walsh coefficients checked (including zeros at odd degree):', check_coefficients())
    print('Cubic signed stars, tetrahedron frames, repeated-neighborhood frames:', check_cubic())
    print('Sharp four-regular fixture, selected patches and final loss:', check_four_regular())
    print('Signed even-cycle inputs with constructed zero-loss words:', check_cycles())
    print('Regular graph runs and independently scored clean patches:', check_regular_graphs())
