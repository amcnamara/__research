"""Exact local and clock bounds for the microscopic cold-start heat bath."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial

from interior_selector_marginal import A, private


def exp_minus_interval(x):
    # Taylor's theorem at zero bounds the remainder with its alternating sign.
    upper = sum((-x) ** i / factorial(i) for i in range(15))
    lower = upper - x**15 / factorial(15)
    return lower, upper


def right_heat_baths():
    checks = 0
    for c, u, outside, shift in product(range(2), range(3), range(3), range(3)):
        weights = [private(c)[u][v] * (A + (v == (outside + shift) % 3))
                   for v in range(3)]
        p0 = F(weights[0], sum(weights))
        assert 1 - p0 >= F(33, 50) and p0 < F(34, 100)
        checks += 1
    local = []
    for left, right, mark, u, v in product(range(2), range(2), range(2), range(3), range(3)):
        if (not left and u) or (not right and (v or mark)) or (mark and not v):
            continue
        actual = int(u == 0 and v != 0) - int(u == v and v != 0)
        certified = int(not left and mark) - int(left and right)
        ratio = F(private(0)[u][v], private(1)[u][v])
        assert ratio == F(A + 1, A)**actual and actual >= certified
        local.append((actual, certified))
    triples = 0
    for cells in product(local, repeat=3):
        assert sum(x for x, _ in cells) >= sum(y for _, y in cells)
        triples += 1
    return checks, triples


def clock_bounds():
    t = F(2, 5)
    xlo, xhi = exp_minus_interval(t)
    lower_ideal = xlo / 2 * ((1 - xhi**3) / 3 + (1 - xhi**4) / 4)
    assert lower_ideal > F(1449, 10000)
    assert 96 * 2559 * 2 * (F(1, 3) + F(1, 81)) > 169000
    early_slope = F(24, 25) * (F(33, 50) * F(23, 25) / 342 - F(2, 25) / 341)
    assert early_slope > F(1, 680)
    for q in (F(76, 1000), F(33, 100)):
        assert q * (F(33, 50) * (1 - q) / 342 - q / 341) > F(1, 10000)
    assert 1 - exp_minus_interval(F(2, 25))[1] > F(76, 1000)
    assert 1 - xlo < F(33, 100)
    e_minus_one_upper = exp_minus_interval(F(1))[1]
    error = xhi * F(680, 169000) + t * e_minus_one_upper**16
    assert error < F(28, 10000) and lower_ideal - error > F(142, 1000)
    assert exp_minus_interval(F(126, 100))[0] > F(28, 100)
    assert F(99, 100) * (1 - exp_minus_interval(F(3, 10))[1]) > F(1, 4)
    # 8/15 + ln(4)/3 < 1 follows from 4 < exp(7/5).
    assert sum(F(7, 5)**i / factorial(i) for i in range(7)) > 4
    # Two Poisson tail exponents for transferring the fixed sweep budget.
    assert F(2, 5) * F(1, 40)**2 / (2 + F(1, 40)) > F(1, 10000)
    assert F(42, 100) * F(1, 42)**2 / 2 > F(1, 10000)
    return float(lower_ideal), float(error)


def clause_orders(n):
    t = F(67, 100)
    checks = 0
    for first in product(range(3), repeat=n):
        counts = Counter((clause + offset) % n for clause, offset in enumerate(first))
        assert sum(counts.values()) == n
        assert sum(t**(3 + counts[i]) for i in range(n)) >= n * t**4
        checks += 1
    return checks


def cover_words(n):
    assert n % 3 == 0
    cover = {i for i in range(n) if i % 3 == 0}
    clauses = []
    for i in range(n):
        row = tuple((i + j) % n for j in range(3))
        first = next(x for x in row if x not in cover)
        clauses.append((first, *(x for x in row if x != first)))
    free = sorted(set(range(n)) - cover)
    for values in product(range(2), repeat=len(free)):
        ones = cover | {x for x, value in zip(free, values) if value}
        assert all(a not in cover and (b in ones or c in ones) for a, b, c in clauses)
    return 1 << len(free)


def tiny_pin_scan(shift):
    # An exact one-pair ring with a true connector closing the two endpoints.
    def weight(state):
        x, u, v = state
        return private(1 - x)[u][v] * (A + (v == (u + shift) % 3))

    law = {(0, 0, 0): F(1)}
    probabilities = []
    updates = 0
    for _ in range(4):
        new = Counter()
        for state, mass in law.items():
            for site, alphabet in enumerate((2, 3, 3)):
                choices = [(*state[:site], a, *state[site + 1:]) for a in range(alphabet)]
                normalizer = sum(map(weight, choices))
                for proposed in choices:
                    new[proposed] += mass * F(weight(proposed), 3 * normalizer)
                    updates += 1
        assert sum(new.values()) == 1
        law = new
        probabilities.append(sum(p for (x, _, _), p in law.items() if x))
    assert probabilities[0] == F(1, 6)
    # At the second update, a fresh right endpoint favors breaking the pin.
    assert probabilities[1] > F(1, 2) * (1 - F(2, 3)**2)
    return updates


if __name__ == "__main__":
    right, triples = right_heat_baths()
    ideal, error = clock_bounds()
    orders = sum(clause_orders(n) for n in (5, 6, 7))
    covers = sum(cover_words(n) for n in (6, 9, 12))
    updates = sum(tiny_pin_scan(d) for d in range(3))
    print(f"{right} literal endpoint conditionals and {triples:,} three-copy clock certificates.")
    print(f"{orders:,} first-literal placements, {covers} satisfying cover words, "
          f"and {updates} exact miniature-ring transitions.")
    print(f"Certified raw-one density above {ideal:.8f} minus {error:.8f} at 0.4 sweeps.")
