"""Exact finite controls for dot-product clause blocks and positive twin walks."""

from fractions import Fraction
from itertools import product


def bit_indices(bits):
    while bits:
        lowest = bits & -bits
        yield lowest.bit_length() - 1
        bits ^= lowest


class DotBlock:
    def __init__(self, q, d, tag):
        assert 0 < tag < q
        self.q, self.d = q, d
        self.coords = [v for v in product(range(q), repeat=d) if any(v)]
        if q == 2:
            # The lexicographic order of the nonzero binary vectors is the
            # order of their binary integers starting at one.
            self.adj = [sum(1 << j for j in range(len(self.coords))
                            if ((i + 1) & (j + 1)).bit_count() % 2 == tag)
                        for i in range(len(self.coords))]
        else:
            self.adj = [sum(1 << j for j, y in enumerate(self.coords)
                            if sum(a * b for a, b in zip(x, y)) % q == tag)
                        for x in self.coords]
        self.diagonal = sum(1 << i for i, row in enumerate(self.adj) if row & (1 << i))
        self.initial_choices = [self.ordered_pairs(nbrs) for nbrs in self.adj]
        self.size = sum(self.initial_choices)

    def ordered_pairs(self, subset):
        return sum((self.adj[v] & subset).bit_count() for v in bit_indices(subset))

    def triples(self):
        for i, row in enumerate(self.adj):
            for j in bit_indices(row):
                for k in bit_indices(row & self.adj[j]):
                    yield i, j, k

    def check_walk(self):
        q, d, n = self.q, self.d, len(self.coords)
        weights = [[0] * n for _ in range(n)]
        for i in range(n):
            assert self.adj[i].bit_count() == q**(d - 1)
            for j in range(i + 1):
                subset = self.adj[i] & self.adj[j]
                if i == j:
                    assert subset.bit_count() == q**(d-1)
                else:
                    assert subset.bit_count() in (0, q**(d-2))
                if not subset:
                    continue
                double = self.ordered_pairs(subset)
                equal = (self.diagonal & subset).bit_count()
                # A pair of different connector vectors counted here is
                # independent: proportional vectors obeying u*v=tag coincide.
                weights[i][j] = weights[j][i] = q * double - (q - 1) * equal
        worst = Fraction(0)
        for i, row in enumerate(weights):
            denominator = self.initial_choices[i] * q**(d - 1)
            assert sum(row) == denominator
            variation = Fraction(sum(abs(value * n - denominator) for value in row),
                                 2 * n * denominator)
            worst = max(worst, variation)
        return worst


def signed_image():
    q, d = 5, 3
    clauses = [((0, 1, 2), (1, 0, 0)), ((0, 1, 3), (0, 0, 1))]
    blocks = [DotBlock(q, d, i + 1) for i in range(len(clauses))]
    lifted = [(s, f, b, list(b.triples())) for (s, f), b in zip(clauses, blocks)]
    pair_tags = {}
    for n, (scope, _, block, rows) in enumerate(lifted):
        assert len(rows) == block.size
        for copies in rows:
            for left, right in ((0, 1), (0, 2), (1, 2)):
                key = ((scope[left], copies[left]), (scope[right], copies[right]))
                assert pair_tags.setdefault(key, n) == n

    for word in product((0, 1), repeat=4):
        expected = sum(b.size * (tuple(word[i] for i in s) == f) for s, f, b, _ in lifted)
        constant = [[bit] * len(blocks[0].coords) for bit in word]
        observed = sum(sum(tuple(constant[i][u] for i, u in zip(s, copies)) == f
                           for copies in rows) for s, f, _, rows in lifted)
        assert observed == expected
    # Site 1 passes both clauses on its own, so the other three twin sets
    # can vary arbitrarily without spoiling an exact satisfying lift.
    n = len(blocks[0].coords)
    Y = [[(i + 5 * c) % 7 < 3 for i in range(n)] for c in range(4)]
    Y[1] = [True] * n
    totals = []
    for s, f, _, rows in lifted:
        errors = sum(tuple(Y[i][u] for i, u in zip(s, copies)) == f for copies in rows)
        parity = sum(sum(Y[i][u] for i, u in zip(s, copies)) % 2 == sum(f) % 2
                     for copies in rows)
        assert errors == 0
        totals.append(parity)
    assert all(totals)
    # With the same nonconstant arrays, count a general forbidden corner and
    # compare its observed frequency to independently sampled twin signs.
    for s, f, b, rows in lifted:
        for corner in product((False, True), repeat=3):
            empirical = Fraction(sum(tuple(Y[i][u] for i, u in zip(s, copies)) == corner
                                     for copies in rows), b.size)
            independent = Fraction(1)
            for i, val in zip(s, corner):
                independent *= Fraction(Y[i].count(val), n)
            assert abs(empirical - independent) <= Fraction(1, 16)
    return [b.size for b in blocks]


def parameter_checks():
    for q in (53, 101, 257, 1021):
        n = q**7 - 1
        lower = Fraction((q**5 - q**2) * (q**4 - 1), (q**11 + q**6) * q**5)
        assert lower < Fraction(1, n)
        assert 1 - (q**7 - q) * lower < Fraction(2, q**3)
        discrepancy = Fraction(3 * n**2, q**15)
        assert discrepancy < Fraction(3, q)
        assert 2 * discrepancy / (1 - discrepancy) < Fraction(6, q - 3)


if __name__ == "__main__":
    binary = DotBlock(2, 7, 1)
    variation = binary.check_walk()
    assert variation < Fraction(2, 2**3)
    assert abs(Fraction(binary.size, 2**18) - 1) < Fraction(3, 2)
    masses = signed_image()
    parameter_checks()
    print(f"127 binary twins, {binary.size} ordered triples, 16129 transition entries; "
          f"exact largest TV {variation}; two F5 tags with masses {masses}; "
          "16 constant lifts and one nonconstant satisfying lift; 4 quantitative checks")
