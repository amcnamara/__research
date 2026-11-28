"""Exact checks of a cut counterexample and of projected determinant laws."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random


BINARY = (98, 57, 112, 26, 46, 55, 69)


def binary_minor(rows, mask):
    restricted = [row & mask for i, row in enumerate(rows) if mask >> i & 1]
    for j in range(len(rows)):
        if not mask >> j & 1:
            continue
        pivot = next((i for i, row in enumerate(restricted) if row >> j & 1), None)
        if pivot is None:
            return 0
        row = restricted.pop(pivot)
        restricted = [other ^ row if other >> j & 1 else other for other in restricted]
    return 1


def counterexample():
    assert all((row >> j & 1) == (BINARY[j] >> i & 1)
               for i, row in enumerate(BINARY) for j in range(len(BINARY)))
    universe = (1 << len(BINARY)) - 1
    passing = {s for s in range(universe + 1) if binary_minor(BINARY, s)}
    cuts = {s for s in passing if universe ^ s in passing}
    full_table = Counter(s & 7 for s in passing)
    cut_table = Counter(s & 7 for s in cuts)
    assert [full_table[i] for i in range(8)] == [12, 8, 12, 8, 8, 4, 8, 12]
    assert [cut_table[i] for i in range(8)] == [10, 2, 2, 2, 2, 2, 2, 10]
    assert Fraction(cut_table[0], len(cuts)) > Fraction(1, 4)
    # At the other six variables (-i,-i,-i,-i,-i,0), obtain the two
    # Gaussian-integer coefficients of the remaining variable.
    coefficients = [sum((-1j)**((s & 62).bit_count()) for s in passing
                        if not s & 64 and s & 1 == bit) for bit in (0, 1)]
    assert coefficients == [-4+2j, 2+2j]
    assert -coefficients[0]/coefficients[1] == 0.5-1.5j
    return len(cuts), len(passing)


def signed_lifts(rows):
    n = len(rows)
    diag = sum(1 << i for i, row in enumerate(rows) if row >> i & 1)
    lift = [row ^ diag ^ (1 << n) if diag >> i & 1 else row for i, row in enumerate(rows)]
    lift.append(diag)
    edges = [(i, j) for i, j in combinations(range(n+1), 2) if lift[i] >> j & 1]
    forest = list(range(n+1))

    def root(i):
        while forest[i] != i:
            i = forest[i]
        return i

    extra = []
    for i, j in edges:
        if root(i) == root(j):
            extra.append((i, j))
        else:
            forest[root(j)] = root(i)
    passing = 0
    for setting in range(1 << len(extra)):
        signed = dict.fromkeys(edges, 1)
        for index, edge in enumerate(extra):
            if setting >> index & 1:
                signed[edge] = -1
        pfaffian = [0] * (1 << (n+1))
        pfaffian[0] = 1
        for mask in range(1, len(pfaffian)):
            if mask.bit_count() % 2:
                continue
            first = (mask & -mask).bit_length()-1
            tail = mask ^ (1 << first)
            sign = 1
            for j in range(first+1, n+1):
                if tail >> j & 1:
                    pfaffian[mask] += sign * signed.get((first, j), 0) * pfaffian[tail ^ (1 << j)]
                    sign = -sign
            if abs(pfaffian[mask]) > 1:
                break
        else:
            passing += 1
    return len(edges), 1 << len(extra), passing


def real_minor(matrix, subset):
    # Fraction elimination, with the order-zero minor equal to one.
    rows = [[Fraction(matrix[i][j]) for j in subset] for i in subset]
    det = Fraction(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[pivot], rows[j] = rows[j], rows[pivot]
            det = -det
        det *= rows[j][j]
        for i in range(j+1, len(rows)):
            scale = rows[i][j] / rows[j][j]
            for k in range(j+1, len(rows)):
                rows[i][k] -= scale * rows[j][k]
    return det


def projected_pairs():
    rng = Random(19842)
    comparisons = 0
    for n in range(2, 8):
        for _ in range(4):
            v = [rng.randrange(-1, 2) for _ in range(n)]
            matrix = [[a*b for b in v] for a in v]
            for i, j in combinations(range(n), 2):
                skew = rng.randrange(-2, 3)
                matrix[i][j] += skew
                matrix[j][i] -= skew
            masks = range(1 << n)
            activities = [rng.randrange(1, 4) for _ in range(n)]
            weights = []
            for s in masks:
                subset = [i for i in range(n) if s >> i & 1]
                w = real_minor(matrix, subset)
                for i in subset:
                    w *= activities[i]
                weights.append(w)
            total = sum(weights)
            assert min(weights) >= 0
            for d in range(1, n+1):
                prefix = (1 << d)-1
                marginal = Counter()
                for s, w in enumerate(weights):
                    marginal[s & prefix] += w
                for s in range(1 << (d-1)):
                    assert 4**((d+1)//2)*marginal[s]*marginal[s ^ prefix] <= total**2
                    comparisons += 1
    return comparisons


if __name__ == "__main__":
    print("Complementary masks and full feasible words:", *counterexample())
    lift = signed_lifts(BINARY)
    assert lift == (17, 1024, 0)
    print("Bordered edges, signings tested up to switching, principally unimodular:", *lift)
    print("Positive real marginal endpoint comparisons:", projected_pairs())
