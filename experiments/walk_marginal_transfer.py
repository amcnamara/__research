"""Exact walk-survival and marginal controls on the lazy four-cycle."""

from collections import Counter
from fractions import Fraction
from itertools import product


def visited_sets(length):
    """Two of four equally likely transitions stay put, one goes each way."""
    counts = Counter()
    for start in range(4):
        for steps in product((0, 0, 1, -1), repeat=length - 1):
            vertex = start
            visited = 1 << vertex
            for step in steps:
                vertex = (vertex + step) % 4
                visited |= 1 << vertex
            counts[visited] += 1
    assert sum(counts.values()) == 4**length
    return counts


def survival(counts, allowed):
    passed = sum(n for visited, n in counts.items() if visited & allowed == visited)
    return Fraction(passed, sum(counts.values()))


# Slot multiplicities give the three native tests weights 1/4, 1/4, 1/2.
# The second test reads one variable twice. The final two slots repeat a test.
TESTS = ((0, 1, {(0, 0), (1, 1)}), (1, 1, {(1, 1)}), (2, 3, {(0, 0), (1, 1)}))
SLOTS = (0, 1, 2, 2)
LAW = {(u, v, u ^ v, u): Fraction(1 + 2 * u + v, 10)
       for u, v in product(range(2), repeat=2)}


def marginal(scope, values):
    return sum(mass for word, mass in LAW.items()
               if tuple(word[i] for i in scope) == values)


def intersection_from_marginals(visited):
    test_ids = {test for slot, test in enumerate(SLOTS) if visited & (1 << slot)}
    tests = [TESTS[test] for test in test_ids]
    scope = sorted({i for left, right, _ in tests for i in (left, right)})
    total = Fraction(0)
    for values in product(range(2), repeat=len(scope)):
        pinned = dict(zip(scope, values))
        if all((pinned[i], pinned[j]) in allowed for i, j, allowed in tests):
            total += marginal(scope, values)
    return total


def check_repairs():
    # Parity reweights a six-bit law. Each bit given all five others still
    # has both probabilities at least 1/3. Score the five path inequalities.
    words = tuple(product(range(2), repeat=6))
    weights = {w: 1 + sum(w) % 2 for w in words}
    centers = (1, 4)
    bad = (0, 1, 0)
    second_mass = Counter()
    first_mass = Counter()
    repaired_counts = Counter()
    def loss(x):
        return sum(a != b for a, b in zip(x, x[1:]))

    for w, mass in weights.items():
        first_mass[w[:3]] += mass
        if w[3:] == bad:
            second_mass[w[:3]] += mass
        output = list(w)
        expected_gain = 0
        for i in centers:
            left, current, right = w[i - 1:i + 2]
            output[i] = int(left + right == 2)  # majority, ties go to zero
            expected_gain += int(left == right != current) * 2
        assert loss(w) - loss(output) == expected_gain
        repaired_counts[tuple(output)] += mass
    for prefix, mass in first_mass.items():
        assert Fraction(second_mass[prefix], mass) >= Fraction(1, 3)**3
    # A repaired center depends only on its two neighbors with this tie rule.
    for a, b in product(range(2), repeat=2):
        from_repairs = sum(mass for w, mass in repaired_counts.items() if (w[1], w[4]) == (a, b))
        from_inputs = sum(mass for w, mass in weights.items()
                          if (w[0] & w[2], w[3] & w[5]) == (a, b))
        assert from_repairs == from_inputs
    print("64 correlated repair gains, 8 conditional pattern bounds and 4 repaired marginals passed")


def main():
    # The eigenvalues of this lazy cycle are 1, 1/2, 1/2, 0.
    assert sum(LAW.values()) == 1
    for length in range(1, 6):
        counts = visited_sets(length)
        for allowed in range(16):
            density = Fraction(allowed.bit_count(), 4)
            value = survival(counts, allowed)
            assert density**length <= value <= density * (density + Fraction(1, 2))**(length - 1)

        direct = Fraction(0)
        for word, mass in LAW.items():
            passed_slots = 0
            for slot, test in enumerate(SLOTS):
                i, j, allowed = TESTS[test]
                if (word[i], word[j]) in allowed:
                    passed_slots |= 1 << slot
            direct += mass * survival(counts, passed_slots)
        queried = sum(n * intersection_from_marginals(mask) for mask, n in counts.items())
        assert direct == queried / sum(counts.values())
    print("80 two-sided survival bounds and 5 weighted joint scores passed on 1,364 walks")
    check_repairs()


if __name__ == "__main__":
    main()
