"""Exact controls for the uniform spectrum conditioned on the distant pair."""

from collections import Counter
from fractions import Fraction
from itertools import product


def gate_loss(p, r, leaf):
    return int(p != r and leaf != r)


def check_private_inputs():
    # Two reward leaves share a parent. Their distinct references interact;
    # coupling them changes exterior phases but leaves the fair gates valid.
    counts = Counter()
    for p, r, s, a, b in product((0, 1), repeat=5):
        counts[p != r, p != s] += 1
        costs = [gate_loss(p, r, x) + gate_loss(p, s, y) + 3*(r != s)
                 for x, y in product((0, 1), repeat=2)]
        predicted = Counter(3*(r != s) + x*(p != r) + y*(p != s)
                            for x, y in product((0, 1), repeat=2))
        assert Counter(costs) == predicted
    assert set(counts.values()) == {8}


def small_graph_check():
    # Mixed-sign triangle, path to the marked right endpoint, parallel edge.
    edges = [(0, 1, 2), (0, 2, -1), (1, 2, 3), (2, 3, -2), (3, 4, 1), (0, 1, 1)]
    n = 5
    spins = list(product((-1, 1), repeat=n))
    # w = -i*tan(tJ) is only required for the physical bound. The exact
    # edge-set identities and deletion induction work with rational w as well.
    weights = [Fraction(strength, 1000) for _, _, strength in edges]
    for subset in range(1 << n):
        chosen = [e for e, (i, j, _) in enumerate(edges) if (subset >> i) & (subset >> j) & 1]
        even = marked = Fraction(0)
        for take in range(1 << len(chosen)):
            boundary, weight = 0, Fraction(1)
            for k, e in enumerate(chosen):
                if take >> k & 1:
                    i, j, _ = edges[e]
                    boundary ^= (1 << i) | (1 << j)
                    weight *= weights[e]
            if boundary == 0:
                even += weight
            if boundary == 17:
                marked += weight
        assert abs(even - 1) < Fraction(1, 100)
        direct = sum(x[0]*x[4]*product_of(1+weights[e]*x[edges[e][0]]*x[edges[e][1]]
                                         for e in chosen) for x in spins) / len(spins)
        assert direct == marked
        s = 2 * 4**2 * max(map(abs, weights))
        assert abs(marked/even) <= 2 * s**3 / (1-s)
    print("32 induced graphs matched the exact odd-boundary expansion")


def product_of(factors):
    result = 1
    for x in factors:
        result *= x
    return result


def multiply(poly, terms):
    result = [0] * (len(poly) + max(terms))
    for power, coefficient in terms.items():
        for j, value in enumerate(poly):
            result[j + power] += coefficient * value
    return result


def path_counts(length, gate_count, gaps):
    # On a tree the path bond flips are independent. The parity is their
    # signed product. Use independent copies of the private reward table.
    result = [1]
    for _ in range(length):
        result = multiply(result, {0: 1, 1: -1})
    for _ in range(gate_count):
        result = multiply(result, gaps)
    return result


def exact_histograms():
    for length in (1, 2, 3, 4):
        for k in (0, 1, 2):
            # Each private gate triangle can attach at any path site.
            signed = Counter()
            for word in product((0, 1), repeat=length + 1 + 2*k):
                x = sum(word[i] != word[i+1] for i in range(length))
                for i in range(k):
                    r, leaf = word[length+1+2*i:length+3+2*i]
                    x += gate_loss(word[i], r, leaf)
                signed[x] += 1 if word[0] == word[length] else -1
            predicted = path_counts(length, k, {0: 3, 1: 1})
            assert all(signed[j] == 2*val for j, val in enumerate(predicted))
            assert sum(signed.values()) == 0
            for j in range(length):
                assert sum(x**j * count for x, count in signed.items()) == 0
    print("12 exact private-gate path histograms and their distance-order zeros")


if __name__ == "__main__":
    check_private_inputs()
    small_graph_check()
    exact_histograms()
