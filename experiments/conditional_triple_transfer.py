"""Independent finite checks for the conditional three-copy sampler bound."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, isqrt, prod
from random import Random


def check_prefix_trees():
    # Endpoint probabilities are a^2/32 and b^2/32. The six other outcomes
    # carry the residual mass, which never enters a clean prefix.
    kernels = [(a, b) for a, b in product(range(6), repeat=2)
               if a*a + b*b <= 32 and a + b <= 7]
    cases = 0
    for root, left, right in product(kernels, repeat=3):
        leaf_weights = [root[i]**2 * child[j]**2
                        for i, child in enumerate((left, right)) for j in range(2)]
        # Both sides are the two-block affinity multiplied by 64.
        direct = sum(isqrt(weight) for weight in leaf_weights)
        assert direct == root[0] * sum(left) + root[1] * sum(right)
        assert direct <= 49
        cases += 1
    return cases


def check_shared_switch():
    shared = Fraction(23, 24)
    for k in (2, 3, 4):
        words = list(product(range(8), repeat=k))
        clean = [word for word in words if all(bit in (0, 7) for bit in word)]
        law = {word: (1-shared) / 8**k for word in words}
        for word in clean:
            law[word] += shared / 2**k
        assert sum(law.values()) == 1
        for i in range(k):
            endpoint = [sum(p for w, p in law.items() if w[i] == b) for b in (0, 7)]
            assert endpoint == [Fraction(31, 64)] * 2
        prefix_mass = sum(p for w, p in law.items() if w[0] == 0)
        next_mass = sum(p for w, p in law.items() if w[0] == 0 and w[1] in (0, 7))
        assert next_mass / prefix_mass == Fraction(123, 124)
        direct_moment = sum(1 / (4**k * law[w]) for w in clean)
        assert direct_moment == 1 / (shared + (1-shared) / 4**k)
        if k == 2:
            assert direct_moment == Fraction(128, 123)
        # Independent blocks with leakage attain the promised one-component rate.
        one = [Fraction(1, 192)] * 8
        one[0] = one[7] = Fraction(31, 64)
        assert sum(one) == 1
        assert sum(1 / (4**k * prod(one[b] for b in w))
                   for w in clean) == Fraction(32, 31)**k


def check_disjoint_mixture():
    # Neither component covers both first-block endpoints. The mixture covers
    # every clean word and makes the square-root mixture bound an equality.
    weights = (Fraction(9, 25), Fraction(16, 25))
    c = Fraction(31, 32)
    for k in range(1, 7):
        masses = [weights[w[0]] * (c/2)**(k-1) for w in product(range(2), repeat=k)]
        reference = masses[0]
        root_ratios = []
        for mass in masses:
            ratio = mass / reference
            root = Fraction(isqrt(ratio.numerator), isqrt(ratio.denominator))
            assert root**2 == ratio
            root_ratios.append(root)
        affinity_squared = reference * sum(root_ratios)**2 / 2**k
        assert affinity_squared == Fraction(49, 50) * c**(k-1)
        assert sum(1 / (4**k * p) for p in masses) == 1 / (4*prod(weights)*c**(k-1))


def principal_parities(rows):
    """For symmetric binary matrices only involutions survive determinant parity."""
    dimension = len(rows)
    feasible = [1]
    for sites in range(1, 1 << dimension):
        i = (sites & -sites).bit_length() - 1
        rest = sites ^ (1 << i)
        value = rows[i][i] * feasible[rest]
        for j in range(i + 1, dimension):
            if rest & (1 << j) and rows[i][j]:
                value ^= feasible[rest ^ (1 << j)]
        feasible.append(value)
    return feasible


def visible_table(feasible, weights, twist, first):
    table = [[0]*8 for _ in range(8)]
    for word in range(len(feasible)):
        if feasible[word ^ twist]:
            mass = prod(pair[(word >> i) & 1] for i, pair in enumerate(weights))
            table[(word >> first) & 7][(word >> (3-first)) & 7] += mass
    return table


def check_pinning():
    rng = Random(5624)
    reached = dead = 0
    for trial in range(12):
        rows = [[0]*8 for _ in range(8)]
        for i in range(8):
            for j in range(i + 1):
                rows[i][j] = rows[j][i] = rng.randrange(2)
        feasible = principal_parities(rows)
        twist = rng.randrange(256)
        weights = [[rng.randrange(1, 5), rng.randrange(1, 5)] for _ in rows]
        if trial % 2 == 0:
            weights[trial % 6][1 ^ ((twist >> (trial % 6)) & 1)] = 0
        for first in (0, 3):
            table = visible_table(feasible, weights, twist, first)
            assert sum(map(sum, table)) > 0
            for prefix, expected in enumerate(table):
                pinned = [pair.copy() for pair in weights]
                for i in range(3):
                    pinned[first+i][1 ^ ((prefix >> i) & 1)] = 0
                pinned_table = visible_table(feasible, pinned, twist, first)
                actual = list(map(sum, zip(*pinned_table)))
                assert actual == expected
                total = sum(actual)
                if total == 0:
                    dead += 1
                    continue
                a, b = actual[0], actual[7]
                # Clear the square root in (sqrt(a)+sqrt(b))^2/(2 total) <= 31/32.
                residual = 31 * total - 16 * (a+b)
                assert residual >= 0 and residual**2 >= 4 * 16**2 * a*b
                reached += 1
    assert reached and dead
    return reached, dead


def check_physical_penalty():
    invalid_guards = [(s, literal, gate) for s, literal, gate in product(range(2), repeat=3)
                      if gate != (s & (1-literal))]
    wrong_xor = [(1 ^ a ^ b, a, b) for a, b in product(range(2), repeat=2)]
    for x, y in product(range(2), repeat=2):
        histogram = Counter()
        for output, *gates in product(range(2), repeat=5):
            cost = 0
            for (bad_output, bad_x, bad_y), gate in zip(wrong_xor, gates):
                front_literal = int(output != bad_output)
                cost += invalid_guards.count((1, front_literal, gate))
                cost += int(gate == 1 and x == bad_x and y == bad_y)
            histogram[cost] += 1
            if cost == 0:
                assert output == x ^ y
        assert [histogram[i] for i in range(6)] == [comb(5, i) for i in range(6)]
    for k in range(1, 10):
        multiplicities = Counter((x ^ (x >> 1)) & ((1 << k) - 1)
                                 for x in range(1 << (k+1)))
        assert len(multiplicities) == 1 << k and set(multiplicities.values()) == {2}
    assert 16 * 96 + 5 * 24 == 1656
    assert 100 * 32**22 > 201 * 31**22
    assert 201 * (22 * 3312) < 2**95


if __name__ == "__main__":
    print(f"Verified {check_prefix_trees()} two-step kernels including zero-mass prefixes.")
    check_shared_switch()
    print("Shared switch: marginal squared affinity 31/32, then 123/124 after a clean triple.")
    check_disjoint_mixture()
    print("Verified disjoint-support mixture moments and affinities at six path lengths.")
    reached, dead = check_pinning()
    print(f"Hidden marginal versus hard pin: {reached} reachable and {dead} impossible prefixes.")
    check_physical_penalty()
    print("Verified four XOR packet histograms, path multiplicities and the finite k/22 exponent.")
