"""Check SAT zero detection and the decision gap with the exact clock period given."""

from itertools import product
from math import prod


def clocks_for_formula(primes, clauses):
    clocks = [(0, 1)]
    for clause in clauses:
        period = prod({primes[abs(literal) - 1] for literal in clause})
        values = []
        for s in range(period):
            satisfied = any(((s + 1) % primes[abs(literal) - 1] == 0) == (literal > 0)
                            for literal in clause)
            values.extend((int(not satisfied), 1))
        clocks.append(tuple(values))
    for prime in primes:
        clocks.append(tuple(int(t % (2 * prime) == 2 * prime - 1) for t in range(2 * prime)))
    return clocks


def integer_recurrence(clocks):
    """Monic coefficients, in ascending order, of a product of X**period - 1."""
    coefficients = [1]
    for period in sorted({len(clock) for clock in clocks}):
        updated = [0] * (len(coefficients) + period)
        for i, coefficient in enumerate(coefficients):
            updated[i] -= coefficient
            updated[i + period] += coefficient
        coefficients = updated
    return [(i, value) for i, value in enumerate(coefficients) if value]


def full_period(clocks, period):
    return [sum(clock[t % len(clock)] for clock in clocks) for t in range(period)]


def check_three_variables():
    primes = (2, 3, 5)
    period = 2 * prod(primes)
    words = list(product(range(2), repeat=len(primes)))
    for mask in range(256):
        forbidden = {word for i, word in enumerate(words) if mask & (1 << i)}
        clauses = [tuple(-i if bit else i for i, bit in enumerate(word, 1)) for word in forbidden]
        clocks = clocks_for_formula(primes, clauses)
        values = full_period(clocks, period)
        assert all(any(values[t] != values[(t + d) % period] for t in range(period))
                   for d in range(1, period) if period % d == 0)
        terms = integer_recurrence(clocks)
        assert all(sum(c * values[(t + i) % period] for i, c in terms) == 0 for t in range(period))
        bound = len(clauses) + 1 + len(primes)
        scale = 1 << (3 * bound - 1).bit_length()
        seen = set()
        for t, value in enumerate(values):
            word = tuple(int((t // 2 + 1) % p == 0) for p in primes)
            witness = t % 2 == 0 and word not in forbidden
            if value == 0:
                seen.add(word)
            numerator = scale // 3 + 1 - value
            assert 0 <= numerator <= scale
            assert (value == 0) == witness
            assert (scale < 3 * numerator < 2 * scale) == witness
        assert seen == set(words) - forbidden
    return 256 * period


def check_same_period_pair():
    primes = (2, 3, 5, 7, 11, 13)
    period = 2 * prod(primes)
    units = [(i,) for i in range(1, len(primes) + 1)]
    yes = clocks_for_formula(primes, units + [(1,)])
    no = clocks_for_formula(primes, units + [(-1,)])
    assert integer_recurrence(yes) == integer_recurrence(no)
    yes_values, no_values = full_period(yes, period), full_period(no, period)
    for values in (yes_values, no_values):
        assert values[-1] == max(values) and values.count(values[-1]) == 1
    assert yes_values.index(0) == period - 2 and yes_values.count(0) == 1
    assert min(no_values) > 0
    return period, yes_values.index(0)


if __name__ == "__main__":
    print("Exact recurrence and gap checks:", check_three_variables())
    print("Common least period and first YES zero:", check_same_period_pair())
