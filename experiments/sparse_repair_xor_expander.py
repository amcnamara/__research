"""Check Hamming repairs of independent labels and of the printed XOR source."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb

from sampler_cut_mixtures import balanced, mgg_edges


def minimum_bit_cost(p, q):
    """Direct optimal coupling to one fair target bit for independent inputs."""
    inputs = [(a, b, (p if a else 1 - p) * (q if b else 1 - q))
              for a, b in product(range(2), repeat=2)]
    cost = sum((a + b) * mass for a, b, mass in inputs)
    remaining = Fraction(1, 2)
    # Start with Z=0. Assign half the mass to Z=1 in order of increasing cost.
    for a, b, mass in sorted(inputs, key=lambda item: -sum(item[:2])):
        shift = min(mass, remaining)
        cost += shift * (2 - 2 * (a + b))
        remaining -= shift
    assert remaining == 0
    return cost


def check_single_bit():
    grid = [Fraction(i, 32) for i in range(33)]
    costs = []
    for p, q in product(grid, repeat=2):
        cost = minimum_bit_cost(p, q)
        a, b = (1 - p)*(1 - q), p*q
        formula = 1 - a - b + max(0, 2 * a - 1) + max(0, 2 * b - 1)
        assert cost == formula and (cost + 1) ** 2 >= 2
        costs.append(cost)
    return len(costs), min(costs)


def check_diagonal_repairs(k):
    size = 1 << k
    hist = Counter()
    for left, right in product(range(size), repeat=2):
        label = left | right
        edits = (left ^ right).bit_count()
        ones = left.bit_count() + right.bit_count()
        hist[label, edits, ones] += 1
    expected = {(z, d, 2 * z.bit_count() - d): comb(z.bit_count(), d) * 2**d
                for z in range(size) for d in range(z.bit_count() + 1)}
    assert hist == expected
    with localcontext() as ctx:
        ctx.prec = 60
        one = Decimal(1)
        rate = Decimal(2).sqrt() - one
        p = one - one / Decimal(2).sqrt()
        budget = int((k*rate).to_integral_value(rounding='ROUND_CEILING'))
        diagonal = [Decimal(0)] * size
        for (z, edits, ones), count in hist.items():
            if edits <= budget:
                diagonal[z] += count * p**ones * (one-p)**(2*k-ones)
        weights = [(diagonal[z] + diagonal[size - 1 - z])/2 for z in range(size)]
        moment = sum(one / w for w in weights) / size**2
        assert moment <= 2*(k+1)
    return budget, moment


def crossing_matching(edges, left):
    """Return distinct printed edges in a maximum bipartite crossing matching."""
    incident = {v: [] for v in left}
    for i, (u, v) in enumerate(edges):
        if (u in left) != (v in left):
            a, b = (u, v) if u in left else (v, u)
            incident[a].append((b, i))
    partners = {}

    def augment(a, seen):
        for b, index in incident[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in partners or augment(partners[b][0], seen):
                partners[b] = (a, index)
                return True
        return False

    for a in incident:
        augment(a, set())
    return [(a, b, i) for b, (a, i) in partners.items()]


def check_graph(side):
    n = side**2
    edges = mgg_edges(side)
    cuts = allocations = 0
    for mask in range(1 << n):
        if not balanced(n, mask):
            continue
        left = {v for v in range(n) if mask >> v & 1}
        matching = crossing_matching(edges, left)
        k = len(matching)
        crossings = sum((u in left) != (v in left) for u, v in edges)
        assert 8*k >= crossings and 39*k > n
        cuts += 1
        if side != 2:
            continue
        for layout in range(1 << len(edges)):
            readers = []
            for a, b, i in matching:
                edge = 1 << (n + i)
                readers.append(((1 << a) | edge, 1 << b) if layout >> i & 1
                               else (1 << a, (1 << b) | edge))
            left_sites = mask | layout << n
            assert all(not (la & ~left_sites or rb & left_sites) for la, rb in readers)
            assert all(sum(bool((la | rb) & 1 << site) for la, rb in readers) <= 1
                       for site in range(n + len(edges)))
            labels = Counter()
            for x in range(1 << n):
                outputs = sum((((x >> u) ^ (x >> v)) & 1) << i for i, (u, v) in enumerate(edges))
                word = x | outputs << n
                lbits = tuple((word & la).bit_count() % 2 for la, _ in readers)
                rbits = tuple((word & rb).bit_count() % 2 for _, rb in readers)
                assert lbits == rbits
                labels[lbits] += 1
            assert len(labels) == 2**k and set(labels.values()) == {2**(n - k)}
            allocations += 1
    return cuts, allocations


def check_printed_repairs():
    n, edges = 4, mgg_edges(2)
    left = {0, 1}
    crossing = [i for i, (u, v) in enumerate(edges) if (u in left) != (v in left)]
    width = len(crossing)
    counts = [Counter() for _ in range(width + 1)]
    for x in range(1 << n):
        correct = sum((((x >> u) ^ (x >> v)) & 1) << i for i, (u, v) in enumerate(edges))
        for guesses in range(1 << width):
            outputs = correct
            for j, i in enumerate(crossing):
                outputs = (outputs & ~(1 << i)) | ((guesses >> j & 1) << i)
            mismatch = (outputs ^ correct).bit_count()
            for r in range(mismatch, width + 1):
                counts[r][x] += 1
    moments = []
    for r, atoms in enumerate(counts):
        observed = sum(Fraction(2**(n + width), amount) for amount in atoms.values()) / 4**n
        assert len(atoms) == 2**n
        assert observed == Fraction(2**width, sum(comb(width, j) for j in range(r + 1)))
        moments.append(str(observed))
    return moments


def main():
    bit_cases, minimum = check_single_bit()
    for k in range(1, 8):
        budget, moment = check_diagonal_repairs(k)
    assert (8 - Fraction(36, 39))**2 > 50
    tau, deficit = Fraction(1, 2**15), Fraction(1, 2**36)
    assert 2*tau <= Fraction(1, 128)**2
    assert 2*(1+2/tau)*deficit < Fraction(1, 512)**2
    assert Fraction(1, 128)+Fraction(1, 512) < Fraction(1, 100)
    assert Fraction(141, 100)**2 < 2
    assert deficit/39-1104*Fraction(1, 2**95) > Fraction(1, 2**42)
    print(f"One-bit transport grid: {bit_cases} exact optima, minimum {minimum}.")
    print(f"Biased OR multiplicities verified through k=7. At k=7, r={budget}, C={moment:.9f}.")
    print(f"Graph (vertex cuts, checked allocations): side 2 {check_graph(2)}, side 3 {check_graph(3)}.")
    print("Printed crossing-edge repair moments at radii 0 through 4:", ", ".join(check_printed_repairs()))


if __name__ == "__main__":
    main()
