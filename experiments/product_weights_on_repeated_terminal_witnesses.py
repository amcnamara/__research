"""Exact controls for terminal support pairs, product tilts and the XOR-ring source."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod


def nonsingular_minor(rows, mask):
    pivots = {}
    for index, row in enumerate(rows):
        if mask & (1 << index):
            vector = row & mask
            while vector:
                pivot = vector.bit_length() - 1
                if pivot not in pivots:
                    pivots[pivot] = vector
                    break
                vector ^= pivots[pivot]
            else:
                return 0
    return 1


def complementary_pairs():
    minima = []
    matrices = 0
    tilted_pairs = 0
    for n in range(1, 6):
        sites = list(combinations_with_replacement(range(n), 2))
        least = 1 << n
        for bits in range(1 << len(sites)):
            rows = [0] * n
            for p, (i, j) in enumerate(sites):
                if (bits >> p) & 1:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            mask_count = 1 << n
            feasible = [nonsingular_minor(rows, s) for s in range(mask_count)]
            full = mask_count - 1
            if feasible[full]:
                both = [feasible[s] * feasible[s ^ full] for s in range(mask_count)]
                count = sum(both)
                least = min(least, count)
                assert count >= 1 << ((n + 1) // 2)
                coefficients = both.copy()
                for i in range(n):
                    for s in range(mask_count):
                        if s & (1 << i):
                            coefficients[s] ^= coefficients[s ^ (1 << i)]
                assert all(not b or s.bit_count() <= n // 2 for s, b in enumerate(coefficients))
            if n <= 3:
                for weights in ([(i + 1, 7 - i) for i in range(n)],
                                [(0, 1)] + [(3, 5)] * (n - 1)):
                    mass = [feasible[s] * prod(weights[i][(s >> i) & 1] for i in range(n))
                            for s in range(mask_count)]
                    total = sum(mass)
                    for w, x in product(range(mask_count), repeat=2):
                        if mass[w] and mass[x]:
                            swaps = 1 << (((w ^ x).bit_count() + 1) // 2)
                            assert swaps**2 * mass[w] * mass[x] <= total**2
                            tilted_pairs += 1
            matrices += 1
        assert least == 1 << ((n + 1) // 2)
        minima.append(least)
    return matrices, minima, tilted_pairs


def path_sources():
    counts = []
    for k in range(1, 9):
        valid = [x for x in range(1 << k) if (x & (x >> 1)) == 0]
        counts.append(len(valid))
        projections = [0] * (1 << k)
        for vertices in range(1 << (k + 1)):
            differences = (vertices ^ (vertices >> 1)) & ((1 << k) - 1)
            projections[differences] += 1
        assert all(count == 2 for count in projections)
    assert counts == [2, 3, 5, 8, 13, 21, 34, 55]
    return counts


def packet_partition():
    u = Fraction(1, 7)
    for a, b in product(range(2), repeat=2):
        summed = 0
        for out in range(2):
            source = (out, a, b)
            weight = 1
            satisfied_count = 0
            for i, j in product(range(2), repeat=2):
                forbidden = (1 ^ i ^ j, i, j)
                head, left, right = [v != f for v, f in zip(source, forbidden)]
                satisfied_count += int(head or left or right)
                weight *= sum(u**(int(s != (not head)) + int(s and not (left or right)))
                              for s in range(2))
            assert (satisfied_count == 4) == (out == (a ^ b))
            summed += weight
        assert summed == (1 + u)**5
    return 4


if __name__ == "__main__":
    print("Symmetric matrices, minimum complementary masks, weighted endpoint pairs:",
          complementary_pairs())
    print("Connected path counts and two-preimage XOR projections:", path_sources())
    print("Independent XOR-gate partition identities:", packet_partition())
