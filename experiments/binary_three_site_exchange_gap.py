"""Binary hidden-fiber exchanges and the extremal real six-column cubic."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from three_copy_affinity_of_projected_terminals import (
    cubic_coefficients, ordinary_table, symmetric_rows,
)


PAIRS = tuple(combinations(range(3), 2))
ALL_X, ALL_Y = 7, 56


def transversal(word):
    return (word ^ 7) | (word << 3)


def exchange(base, i, j):
    if base == ALL_X:
        return (base ^ (1 << i)) | (1 << (3 + j))
    return (base ^ (1 << (3 + i))) | (1 << j)


def check_fiber(cubic):
    for base, other_word in ((ALL_X, 0), (ALL_Y, 7)):
        for i, j in PAIRS:
            k = 3 - i - j
            off = cubic[exchange(base, i, j)]
            assert off == cubic[exchange(base, j, i)]
            endpoint_product = cubic[base] * cubic[transversal(other_word ^ 7 ^ (1 << k))]
            single_product = (cubic[transversal(other_word ^ (1 << i))] *
                              cubic[transversal(other_word ^ (1 << j))])
            assert off == (endpoint_product ^ single_product)


def check_weighted(rows, sites, activities, twist):
    table = ordinary_table(rows, sites, activities, twist)
    cubic = cubic_coefficients(rows, sites, activities, twist)
    assert table == [cubic[transversal(word)] for word in range(8)]
    a, b = table[0], table[7]
    leakage = sum(table[1:7])
    for i, j in PAIRS:
        k = 3 - i - j
        # All visible pairs have product 36, so this ratio is rational.
        r = Fraction(activities[sites[i]][1] * activities[sites[j]][1], 36)
        for base, word, bound in (
            (ALL_X, 0, min(r * a, table[7 ^ (1 << k)] / r)),
            (ALL_Y, 7, min(b / r, r * table[1 << k])),
        ):
            off = cubic[exchange(base, i, j)]
            assert off == cubic[exchange(base, j, i)]
            assert max(0, off - bound)**2 <= table[word ^ (1 << i)] * table[word ^ (1 << j)]
    assert 36 * a * b <= (6 * leakage + max(a, b))**2
    assert 196 * a * b <= (10 * sum(table) - 7 * (a + b))**2
    # Undoing the common endpoint-balancing tilt gives L >= (9/10)(max * min^2)^(1/3).
    assert 1000 * leakage**3 >= 729 * max(a, b) * min(a, b)**2
    assert 34**2 * a * b <= (24 * sum(table) - 17 * (a + b))**2


def check_binary_instances():
    rng = Random(671190)
    divisors = (1, 2, 3, 4, 6, 9, 12, 18, 36)
    fibers = tables = 0
    for n in range(3, 9):
        bits = n * (n + 1) // 2
        matrices = range(1 << bits) if n <= 4 else [rng.getrandbits(bits) for _ in range(24)]
        for code in matrices:
            rows = symmetric_rows(n, code)
            sites = rng.sample(range(n), 3)
            hidden = sorted(set(range(n)) - set(sites))
            twist = rng.getrandbits(n)
            for word in product(range(2), repeat=len(hidden)):
                pins = [(1, 1)] * n
                for site, bit in zip(hidden, word):
                    pins[site] = (1 - bit, bit)
                check_fiber(cubic_coefficients(rows, sites, pins, twist))
                fibers += 1
            weights = [(rng.randrange(1, 6), rng.randrange(1, 6)) for _ in range(n)]
            if hidden and code % 3 == 0:
                weights[hidden[0]] = rng.choice(((1, 0), (0, 1)))
            for site in sites:
                numerator = rng.choice(divisors)
                weights[site] = (36 // numerator, numerator)
            check_weighted(rows, sites, weights, twist)
            tables += 1
    lower = ordinary_table((2, 1, 4), range(3), [(1, 1)] * 3, 0)
    assert lower == [1, 0, 0, 1, 1, 0, 0, 1]
    return fibers, tables


def determinant(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) -
            b[0] * (a[1] * c[2] - a[2] * c[1]) +
            c[0] * (a[1] * b[2] - a[2] * b[1]))


def check_real_relaxation():
    columns = [(3, 0, 0), (0, 3, 0), (0, 0, 3), (-1, 2, 2), (2, -1, 2), (2, 2, -1)]
    cubic = {}
    for triple in combinations(range(6), 3):
        mask = sum(1 << i for i in triple)
        value = determinant(*(columns[i] for i in triple))**2
        is_transversal = ((mask >> 3) ^ (mask & 7)) == 7
        expected = 9 if mask in (ALL_X, ALL_Y) else (1 if is_transversal else 4)
        assert value == 81 * expected
        cubic[mask] = expected
    for mask, value in cubic.items():
        assert value == cubic[63 ^ (((mask & 7) << 3) | (mask >> 3))]
    table = [cubic[transversal(word)] for word in range(8)]
    assert Fraction(2 * table[0], sum(table)) == Fraction(3, 4)
    assert 36 * table[0] * table[7] > (6 * sum(table[1:7]) + max(table[0], table[7]))**2


if __name__ == "__main__":
    fibers, laws = check_binary_instances()
    check_real_relaxation()
    assert 7**25 * (2**95 - 25 * 3312) > 2**12 * 5**25 * 2**95
    assert 423 * 63 - 5 * 73**2 == 4
    assert 17**2 == 2 * 12**2 + 1 and 289 * 6624 < 2**95
    print(f"Checked {6 * fibers:,} binary exchange identities on {fibers:,} pinned fibers,")
    print(f"{6 * laws:,} exchange bounds on {laws:,} weighted marginals, all 20 real minors,")
    print("the balanced-tilt leakage and 12/17 cap on every marginal, the binary example at 1/2,")
    print("and the fixed-strength physical exponent 1/2.")
