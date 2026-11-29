"""Exact promise-domain adversary entries and the cycle reduction for reporting cells."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def is_contraction(matrix):
    """The supplied cross matrices have at most two rows, so test I - S S^T exactly."""
    gram = [[F(i == j) - sum(a*b for a, b in zip(u, v))
             for j, v in enumerate(matrix)] for i, u in enumerate(matrix)]
    if len(gram) == 1:
        return gram[0][0] >= 0
    assert len(gram) == 2
    return min(gram[0][0], gram[1][1]) >= 0 and gram[0][0]*gram[1][1] >= gram[0][1]**2


def check_lift(values, cross, singular, stats):
    # Triangle restricted to its six uniquely answered edge words.
    rows = ((0, 1), (0, 2), (1, 2))
    outer = {}
    for b in product((0, 1), repeat=3):
        failed = [v for v, (i, j) in enumerate(rows) if b[i] ^ b[j] ^ (v == 0)]
        if len(failed) == 1:
            outer[b] = failed[0]

    def weight(b, c):
        if outer[b] == outer[c]:
            return F(0)
        indices = sorted((sum(i << j for j, i in enumerate(b)),
                          sum(i << j for j, i in enumerate(c))))
        return F((-1)**sum(indices) * (2 + (2*indices[0] + indices[1]) % 5), 32)

    groups = [[x for x, bit in enumerate(values) if bit == i] for i in (0, 1)]
    location = {x: j for group in groups for j, x in enumerate(group)}
    price = F(5, 4)
    assert is_contraction(cross)
    filtered = []
    for site in range(2):
        matrix = [[price * q * ((x ^ y) >> site & 1) for y, q in zip(groups[1], row)]
                  for x, row in zip(groups[0], cross)]
        assert is_contraction(matrix)
        filtered.append(matrix)

    def entry(matrix, x, y):
        if values[x] == values[y]:
            return F(x == y)
        if values[x]:
            x, y = y, x
        return matrix[location[x]][location[y]]

    expanded = list(product(range(4), repeat=3))
    bits = {x: tuple(values[xi] for xi in x) for x in expanded}
    expanded = [x for x in expanded if bits[x] in outer]
    vector = {x: prod(singular[values[xi]][location[xi]] for xi in x) for x in expanded}
    for x in expanded:
        b = bits[x]
        block_sums = Counter()
        for y in expanded:
            c = bits[y]
            kernels = [entry(cross, xi, yi) for xi, yi in zip(x, y)]
            lifted = weight(b, c) * prod(kernels)
            block_sums[c] += lifted * vector[y]
            for edge, site in product(range(3), range(2)):
                true_filter = (x[edge] ^ y[edge]) >> site & 1
                masked = weight(b, c) * (b[edge] != c[edge])
                masked *= entry(filtered[site], x[edge], y[edge])
                masked *= prod(k for j, k in enumerate(kernels) if j != edge)
                assert price * lifted * true_filter == masked
                stats["signed filtered entries on the actual outer promise"] += 1
        for c in outer:
            assert block_sums[c] == vector[x] * weight(b, c)
            stats["top-singular-space compression identities"] += 1
    for b in outer:
        assert sum(vector[x]**2 for x in expanded if bits[x] == b) == 1


def check_cycle_embeddings(stats):
    edges = tuple(combinations(range(4), 2))
    row = [[e for e, ends in enumerate(edges) if v in ends] for v in range(4)]
    cycle = {e for e, ends in enumerate(edges) if 3 not in ends}
    for truth in range(1, 255):
        f = [truth >> i & 1 for i in range(8)]
        zero = f.index(0)
        cells = {}
        for x in range(8):
            if x in cells:
                continue
            cell = (x,)
            for j in range(3):
                y = x ^ (1 << j)
                if f[x] == f[y] and y not in cells:
                    cell = tuple(sorted((x, y)))
                    break
            for y in cell:
                cells[y] = cell
        for x in range(8):
            blocks = [x if e in cycle else zero for e in range(6)]
            failed = [v for v in range(4)
                      if (sum(f[blocks[e]] for e in row[v]) % 2) != (v == 0)]
            assert failed == [0]
            name = tuple(cells[blocks[e]] for e in row[0])
            for i, e in enumerate(row[0]):
                if e in cycle:
                    assert name[i] == cells[x]
                    stats["true chart extractions from a uniquely failed cycle vertex"] += 1


def main():
    stats = Counter()
    check_lift((0, 1, 1, 0), [[F(3, 5), F(4, 5)], [F(-4, 5), F(3, 5)]],
               ((F(3, 5), F(-4, 5)), (F(1), F(0))), stats)
    check_lift((0, 1, 1, 1), [[F(3, 5), F(-4, 5), F(0)]],
               ((F(1),), (F(3, 5), F(-4, 5), F(0))), stats)
    check_cycle_embeddings(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
