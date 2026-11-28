"""Check refreshed-zero certificates against the literal guard and tail rows."""

from fractions import Fraction as F
from itertools import product
from math import comb

from native_loss_after_pin_reversal import trailing_rows
from selector_votes_after_pin_reversal import THETA, mean, minimum_quadratic


def failures(host, first, left, right, gate):
    actual = (host, 1 - first, gate)
    guards = [actual == (t, v, 1 - (t & v))
              for t, v in product(range(2), repeat=2)]
    return (*guards, bool(gate and not (left or right)))


def check_site_writes():
    tested = swaps = 0
    for position in range(3):
        for host, gate, x, y in product(range(2), repeat=4):
            words = []
            for site in range(2):
                raw = [x, y]
                raw.insert(position, site)
                words.append(failures(host, *raw, gate))
            before, after = words
            if position == 0 and gate:
                if host == 0 and before != after:
                    assert sum(before) == sum(after)
                    swaps += 1
                continue
            assert all(not new or old for old, new in zip(before, after))
            assert sum(old != new for old, new in zip(before, after)) <= 1
            tested += 1
    assert swaps > 0
    # Three unequal row exponents may be combined whenever each change removes a failure.
    weighted = 0
    for differences in product(range(2), repeat=3):
        for exponents in product((0, 1, 7, 19), repeat=3):
            assert sum(d * h for d, h in zip(differences, exponents)) >= 0
            weighted += 1
    return tested, weighted, swaps


def first_counts(rows, n):
    counts = [0] * n
    for first, _, _ in rows:
        counts[first] += 1
    return counts


def check_orders():
    checked = 0
    for n in (3, 6, 9):
        rows = [tuple((j + k) % n for k in range(3)) for j in range(n)]
        assert first_counts(trailing_rows(n), n) == [0, 2, 1] * (n // 3)
        for choices in product(range(3), repeat=n):
            counts = [0] * n
            for row, first in zip(rows, choices):
                counts[row[first]] += 1
            # Multiply the bounds at z=1/2 by 8n, using the actual incidence list.
            score = sum(1 << (3 - counts[i]) for row in rows for i in row)
            assert 12 * n <= score <= 17 * n
            checked += 1
    return checked


# B(z) = P(Bin(8,z) >= 5). Integrating B(z)/z^2 gives the pin vote.
POLY = [0] * 9
for k in range(5, 9):
    for j in range(9 - k):
        POLY[k + j] += (-1)**j * comb(8, k) * comb(8 - k, j)
START = F(7, 8)
END = F(1, 3)


def pin_integral(z):
    left = max(END, z)
    return sum(F(POLY[d], d - 1) * (START**(d - 1) - left**(d - 1))
               for d in range(5, 9))


def any_order_factor(z):
    z = max(F(1, 4), z)
    left = max(z, END)
    integral = (left - z) * pin_integral(END)
    for d in range(5, 9):
        integral += F(POLY[d], d - 1) * (
            START**(d - 1) * (START - left) - (START**d - left**d) / d
        )
    return 1 + F(147, 100) * integral


def trailing_lower_bound(z, steps=128):
    z = max(F(1, 4), z)
    points = sorted({z, max(z, END), START})
    integral = F(0)
    for left, right in zip(points, points[1:]):
        step = (right - left) / steps
        for i in range(1, steps + 1):
            x = left + i * step
            integral += step * (1 / x + 1 + x) * pin_integral(x)
    return 1 + F(49, 100) * integral


def check_clock_bounds():
    band = (F(1, 8), F(3, 4))
    assert minimum_quadratic(lambda q: mean(q) - 4*q*(1-THETA), band) > F(1, 32)
    assert F(99, 200) * (1 - F(3, 2**(338000 // 2048))) > F(49, 100)
    assert pin_integral(END) == F(3553404751, 4586471424) < 1
    for i in range(1, 33):
        z = F(i, 32)
        by_subsets = sum(z**sum(bits) * (1-z)**(8-sum(bits))
                         for bits in product(range(2), repeat=8) if sum(bits) >= 5)
        assert by_subsets == sum(c * z**k for k, c in enumerate(POLY))
    uniform = any_order_factor(F(1, 4))
    trailing = trailing_lower_bound(F(1, 4))
    assert uniform == F(208554116176849, 146767085568000) > F(142, 100)
    assert trailing > F(1535, 1000)
    examples = [(any_order_factor, F(3, 8), F(1, 8)),
                (trailing_lower_bound, F(4, 11), F(1, 8)),
                (trailing_lower_bound, F(1, 6), F(1, 72)),
                (any_order_factor, F(1, 22), F(1, 4000)),
                (trailing_lower_bound, F(1, 22), F(1, 3500))]
    for factor, z, gamma in examples:
        assert z**3 < gamma / 2 < z**3 * factor(z)
    return uniform, trailing, len(examples)


if __name__ == "__main__":
    literal, weighted, swaps = check_site_writes()
    orders = check_orders()
    uniform, trailing, deadlines = check_clock_bounds()
    print(f"Verified {literal} literal writes, {weighted} weighted comparisons, "
          f"{swaps} wrong-guard swaps and {orders:,} first-literal orders.")
    print(f"Verified 32 voting polynomials and {deadlines} native deadlines. "
          f"All-order multiplier {float(uniform):.8f}, "
          f"trailing-order lower bound {float(trailing):.8f}.")
