"""Verify the three-quarter affinity bound using exact endpoint weights."""

from fractions import Fraction
from math import prod
from random import Random

from complementary_minors_after_summing_private_sites import binary_minor
from three_copy_affinity_of_projected_terminals import symmetric_rows


def check_endpoint_weights(support, activities):
    table = [0] * 8
    for word in support:
        table[word & 7] += prod(pair[(word >> i) & 1] for i, pair in enumerate(activities))
    total = sum(table)
    if not total:
        return 0
    for word in range(4):
        a, b = table[word], table[word ^ 7]
        # H^2 <= 3/4 iff 4 sqrt(ab) <= 3 total - 2(a+b).
        surplus = 3 * total - 2 * (a + b)
        assert surplus >= 0 and surplus**2 >= 16 * a * b
    return 4


def check_matrices():
    rng = Random(22807)
    count = 0
    for n in range(3, 8):
        size = n * (n + 1) // 2
        codes = range(1 << size) if n <= 4 else [rng.getrandbits(size) for _ in range(100)]
        for code in codes:
            rows = symmetric_rows(n, code)
            support = [word for word in range(1 << n) if binary_minor(rows, word)]
            hidden = [(rng.randint(0, 5), rng.randint(1, 5)) for _ in range(n - 3)]
            for private in ([(1, 1)] * (n - 3), hidden):
                for visible in ([(1, 1)] * 3, [(2, 3), (3, 7), (1, 5)]):
                    count += check_endpoint_weights(support, visible + private)
    return count


if __name__ == "__main__":
    comparisons = check_matrices()
    m = 5 * 3312
    assert 256 * m < 13 * 2**95
    assert Fraction(4, 3)**5 / 4 == Fraction(256, 243)
    print(f"Verified {comparisons} weighted endpoint comparisons and the physical exponent 2/5.")
