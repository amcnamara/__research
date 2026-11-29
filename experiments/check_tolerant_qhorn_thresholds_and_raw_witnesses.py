"""Check the fractional deletion rounding and score nearly q-Horn five-occurrence sources."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from random import Random

from check_original_sat_bits_in_repeated_bank_signatures import torus
from tolerant_qhorn_charts_for_the_recovered_sat_clauses import (
    approximate_chart, chart_price, grouped, rounded_chart, tolerant_original_word,
)


def fractional_grid():
    tight = tested = 0
    for a, b, c in combinations_with_replacement(range(61), 3):
        z, y, x = F(a, 60), F(b, 60), F(c, 60)
        price = max(F(0), x+y-1, (x+y+z-1)/2)
        integral = max(F(0), min(y, F(1, 2))-max(F(1, 3), 1-x))
        half = max(F(0), min(z, 1-x, F(1, 2))-F(1, 3))
        assert integral+half <= price
        tight += bool(price and integral+half == price)
        tested += 1
    assert tight == 275
    # Each of these disjoint rows prices exactly one small threshold interval.
    values = {}
    clauses = []
    cells = 31
    scale = 6*cells
    for j in range(cells):
        x = 3*j+1
        clauses.append((x, x+1, x+2))
        values.update({x: 4*cells-j, x+1: 2*cells+j+1, x+2: 0})
    cost, _ = rounded_chart(clauses, [1]*cells, values, scale)
    assert cost == 1 and F(cells, scale) == F(1, 6)
    return tested, tight, cells


def small_charts():
    rng = Random(140337)
    total = assignments = fallback = max_steps = 0
    ratio = F(0)
    for n in range(3, 6):
        possibilities = [tuple(a*b for a, b in zip(scope, signs))
                         for scope in combinations(range(1, n+1), 3) for signs in product((1, -1), repeat=3)]
        for _ in range(20):
            rows = rng.sample(possibilities, rng.randrange(min(6, len(possibilities)), min(12, len(possibilities))+1))
            costs = [rng.randrange(1, 4) for _ in rows]
            chart, value, steps = approximate_chart(rows, costs)
            actual = min(chart_price(rows, dict(zip(range(1, n+1), weights)), costs)
                         for weights in product(range(3), repeat=n))
            assert value == chart_price(rows, chart, costs) and value <= 6*actual
            ratio = max(ratio, F(value, actual) if actual else 0)
            fallback += bool(steps)
            max_steps = max(max_steps, steps)
            assignments += 3**n
            total += 1
    assert fallback and max_steps > 1
    return total, assignments, fallback, max_steps, ratio


def attached_parities(side, cells):
    if cells > side*side//2:
        raise ValueError("retain an untouched half-grid")
    rows = [tuple(-v-1 for v in scope) for scope, _ in torus(side)]
    n = 3*side*side
    for j in range(cells):
        a, b, c = (n+3*j+t for t in (1, 2, 3))
        offset = 5*(side*side-1-j)
        x, y, z = rows[offset]
        rows[offset] = (x, y, -c)
        rows.append((-a, -b, z))
        for hole in (0, 3, 5, 6):
            rows.append(tuple((-1 if hole >> k & 1 else 1)*v for k, v in enumerate((a, b, c))))
    degree = Counter(abs(v) for row in rows for v in row)
    assert len(rows) == 5*(side*side+cells) and set(degree.values()) == {5}
    return rows


def closest(rules, word):
    policy = {}
    distance = 0
    failed = 0
    for sites, holes in grouped(rules).items():
        raw = sum(word[v] << j for j, v in enumerate(sites))
        def key(z):
            repair = raw ^ z
            return repair.bit_count(), tuple(repair >> j & 1 for j in range(3))
        chosen = min(set(range(8))-holes, key=key)
        policy[sites] = chosen
    for row in rules:
        sites = tuple(sorted(map(abs, row)))
        raw = sum(word[v] << j for j, v in enumerate(sites))
        distance += (raw ^ policy[sites]).bit_count()
        failed += not any(word[abs(l)] ^ (l < 0) for l in row)
    return policy, distance, failed


def planted_controls():
    result = []
    for side, cells in ((3, 1), (5, 7), (7, 20), (9, 40)):
        rows = attached_parities(side, cells)
        word, diagnostics = tolerant_original_word(rows)
        assert set(word.values()) == {0} and len(diagnostics) == 1
        assert diagnostics[0][2:] == (4*cells, 0)
        policy, distance, failed = closest(rows, word)
        assert (distance, failed) == (4*cells, cells)
        incidences = defaultdict(list)
        for row in rows:
            sites = tuple(sorted(map(abs, row)))
            for j, v in enumerate(sites):
                incidences[v].append(policy[sites] >> j & 1)
        assert Counter(min(sum(bits), 5-sum(bits)) for bits in incidences.values()) == {0: len(word)-cells, 1: cells}
        planted = dict(word)
        for j in range(cells):
            planted[3*side*side+3*j+1] = 1
        assert all(any(planted[abs(l)] ^ (l < 0) for l in row) for row in rows)
        result.append((len(word), len(rows), cells, distance))
    return result


if __name__ == "__main__":
    print("Fractional charts, tight prices and simultaneous intervals", fractional_grid())
    print("Exact small optimum comparisons, ternary charts and subgradient iterations", small_charts())
    print("Connected positive-density parity obstructions and weighted repairs", planted_controls())
