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


def wall_gate(p, r, leaf, q):
    # The third wall p--r is exterior to the leaf yet matters to the histogram.
    return q * gate_loss(p, r, leaf) + (p != leaf) + (r != leaf) + (p != r)


def check_wall_histograms():
    q = 5
    increments = {0: 1, 2: 2, q+2: 1}
    for p in (0, 1):
        counts = Counter(wall_gate(p, r, leaf, q) for r, leaf in product((0, 1), repeat=2))
        assert counts == increments
    for length, k in [(1, 1), (3, 2), (5, 3)]:
        signed = Counter()
        for word in product((0, 1), repeat=length + 1 + 2*k):
            energy = q * sum(word[i] != word[i+1] for i in range(length))
            for i in range(k):
                r, leaf = word[length+1+2*i:length+3+2*i]
                energy += wall_gate(word[i], r, leaf, q)
            signed[energy] += 1 if word[0] == word[length] else -1
        pred = [1]
        for _ in range(length):
            pred = multiply(pred, {0: 1, q: -1})
        for _ in range(k):
            pred = multiply(pred, increments)
        assert all(signed[j] == 2*val for j, val in enumerate(pred))
    for k, cap in [(16, 50), (64, 10000), (256, 10**7), (1024, 10**12)]:
        length = k.bit_length() - 1
        pred = [1]
        for _ in range(length):
            pred = multiply(pred, {0: 1, q: -1})
        for _ in range(k):
            pred = multiply(pred, increments)
        tv = Fraction(sum(map(abs, pred)), 2**length * 4**k)
        assert 0 < tv < Fraction(1, cap)
        print(f"wall gate table: k={k}, distance={length}, histogram TV={float(tv):.4g}")


def check_overlay():
    # Either, both or neither of the parent/reference may also be among the
    # eight distinct overlay neighbors. Enumerate every such identification.
    cases, q = 0, 5
    for p_slot in range(9):
        for r_slot in list(range(8)) + [9]:
            if p_slot == r_slot:
                continue
            favorable = Counter()
            for bits in range(1 << 10):
                neighbor_ones = (bits & 255).bit_count()
                if neighbor_ones != 4:
                    continue
                p, r = (bits >> p_slot) & 1, (bits >> r_slot) & 1
                e0 = wall_gate(p, r, 0, q) + neighbor_ones
                e1 = wall_gate(p, r, 1, q) + (8 - neighbor_ones)
                assert abs(e1-e0) == (2 if p == r else q)
                favorable[p == r] += 1
            assert min(favorable[False], favorable[True]) >= 1
            cases += 1
    for side in range(5, 50):
        regular = 0
        for i, j in product(range(side), repeat=2):
            neighbors = {((i+t) % side, j) for t in (2*j, -2*j, 2*j+1, -2*j-1)}
            neighbors |= {(i, (j+t) % side) for t in (2*i, -2*i, 2*i+1, -2*i-1)}
            regular += len(neighbors) == 8 and (i, j) not in neighbors
        assert side**2 - regular <= 32*side
    print(f"{cases} overlay neighbor identifications; 45 Margulis template sizes")


if __name__ == "__main__":
    check_private_inputs()
    small_graph_check()
    exact_histograms()
    check_wall_histograms()
    check_overlay()
