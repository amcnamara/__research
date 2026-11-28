"""Exact guard-face parity by exterior coefficients on group cut spaces."""

from functools import reduce
from itertools import combinations, product
from operator import xor
from random import Random

from counting_guard_fibers_by_circulations_between_matching_components import GuardFaces


def times(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a = ((a << 1) ^ (11 if a & 4 else 0)) & 7
        b >>= 1
    return result


MUL = [[times(a, b) for b in range(8)] for a in range(8)]
INV = [0, *(next(b for b in range(1, 8) if MUL[a][b] == 1) for a in range(1, 8))]


def axpy(row, a, vec):
    return [v ^ MUL[a][w] for v, w in zip(row, vec)]


def reduce_vector(vec, pivots):
    v = list(vec)
    for j in sorted(pivots):
        if v[j]:
            v = axpy(v, v[j], pivots[j])
    return v


def extend(rows):
    pivots, selected = {}, []
    for idx, v in enumerate(rows):
        w = reduce_vector(v, pivots)
        j = next((i for i, a in enumerate(w) if a), None)
        if j is not None:
            pivots[j] = [MUL[INV[w[j]]][a] for a in w]
            selected.append(idx)
    return selected


def unit(n, i):
    return [int(i == j) for j in range(n)]


def det(rows):
    rows = [v.copy() for v in rows]
    value = 1
    for i in range(len(rows)):
        j = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if j is None:
            return 0
        rows[i], rows[j] = rows[j], rows[i]
        value = MUL[value][rows[i][i]]
        inv = INV[rows[i][i]]
        for j in range(i+1, len(rows)):
            if rows[j][i]:
                rows[j] = axpy(rows[j], MUL[inv][rows[j][i]], rows[i])
    return value


def coordinate_map(basis, n):
    dim = len(basis)
    all_rows = [v + unit(dim, i) for i, v in enumerate(basis)]
    pivots = {}
    for row in all_rows:
        w = reduce_vector(row, pivots)
        j = next(i for i in range(n) if w[i])
        pivots[j] = [MUL[INV[w[j]]][a] for a in w]

    def coordinates(v):
        z = reduce_vector(v + [0]*dim, pivots)
        assert not any(z[:n])
        return z[n:]

    return coordinates


def spaces(K, S):
    n = len(K)
    outside = set(range(n)) - S
    # The two summands of the boundary lie in disjoint coordinate sets.
    inward = [[v if j in S else 0 for j, v in enumerate(K[i])] for i in sorted(outside)]
    outward = [[v if j in outside else 0 for j, v in enumerate(K[i])] for i in sorted(S)]
    inner = [inward[i] for i in extend(inward)]
    boundary = inner + [outward[i] for i in extend(outward)]
    base = boundary + [unit(n, i) for i in sorted(S)]
    interior = [base[i] for i in extend(base) if i >= len(boundary)]
    return interior, boundary, len(inner)


def coefficient(rows, indices):
    return det([[v[j] for j in indices] for v in rows])


def branch_count(K, groups, reference, face):
    n = len(K)
    widths = []

    def visit(lo, hi):
        S = {j for s in groups[lo:hi] for j in s}
        interior, boundary, degree = spaces(K, S)
        widths.append(len(boundary))
        basis = interior + boundary
        coordinates = coordinate_map(basis, n)
        source_terms = []
        if lo+1 == hi:
            for b in (0, 1) if face[lo] < 0 else (face[lo],):
                rows = [axpy(unit(n, j), reference ^ b, K[j]) for j in groups[lo]]
                source_terms.append(([coordinates(v) for v in rows], 1))
        else:
            mid = (lo+hi)//2
            left = visit(lo, mid)
            right = visit(mid, hi)
            for l, a in left:
                for r, b in right:
                    source_terms.append(([coordinates(v) for v in l+r], MUL[a][b]))
        terms = []
        for selected in combinations(range(len(boundary)), degree):
            indices = list(range(len(interior))) + [len(interior)+j for j in selected]
            value = reduce(xor, (MUL[wt][coefficient(rows, indices)] for rows, wt in source_terms), 0)
            if value:
                terms.append((interior + [boundary[j] for j in selected], value))
        return terms

    result = visit(0, len(groups))
    return reduce(xor, (MUL[value][det(rows)] for rows, value in result), 0), max(widths)


def brute(K, groups, reference, face):
    total = 0
    for g in product(*[(0, 1) if bit < 0 else (bit,) for bit in face]):
        rows = [None]*len(K)
        for bit, group in zip(g, groups):
            for j in group:
                rows[j] = axpy(unit(len(K), j), reference ^ bit, K[j])
        total ^= det(rows)
    return total


def inverse(rows):
    n = len(rows)
    coords = coordinate_map(rows, n)
    return [coords(unit(n, i)) for i in range(n)]


def matmul(A, B):
    return [[reduce(xor, (MUL[x][y] for x, y in zip(row, col)), 0)
             for col in zip(*B)] for row in A]


def implication_cycle(length, both=False):
    # Each old variable implies its successor. A positive unit at site zero
    # leaves the all-one source assignment as the only satisfying word.
    clauses = []
    for i in range(length):
        j = (i+1) % length
        clauses.append([(i, 0), (j, 1)])
        if both:
            clauses.append([(j, 0), (i, 1)])
    clauses.append([(0, 1)])
    occurrences = [x for clause in clauses for x in clause]
    h = len(occurrences)
    p = 2*h
    A = [[0]*p for _ in range(p)]
    U, V = [], []
    groups = [[] for _ in range(h)]

    def add(i, row, vec):
        if any(vec):
            groups[i].append(len(U))
            U.append(unit(p, row))
            V.append(vec)

    i = 0
    for clause in clauses:
        for offset, (_, positive) in enumerate(clause):
            j = i+offset
            target = i+(offset+1) % len(clause)
            A[j] = axpy(unit(p, j), positive, unit(p, target))
            add(j, j, unit(p, target))
        i += len(clause)
    for var in range(length):
        occ = [i for i, (v, _) in enumerate(occurrences) if v == var]
        for j, i in enumerate(occ):
            k = occ[(j+1) % len(occ)]
            A[h+i] = unit(p, h+i)
            add(i, h+i, axpy(unit(p, h+i), 1, unit(p, h+k)))
    alpha = 2
    B = [row.copy() for row in A]
    for u, v in zip(U, V):
        j = u.index(1)
        B[j] = axpy(B[j], alpha, v)
    normalizer = det(B)
    assert normalizer
    K = matmul(matmul(V, inverse(B)), list(zip(*U)))
    if both:
        bits = lambda row: sum(1 << j for j, v in enumerate(row) if v)
        base = sum(bits(row) << (p*i) for i, row in enumerate(A))
        factors = [[(bits(U[j]), bits(V[j])) for j in group] for group in groups]
        circuit = GuardFaces(p, base, factors)
        assert circuit.width == length+1 and sum(circuit.active) == 4*length
        return K, groups, normalizer
    for mask in range(1, 1 << h):
        delta = [[0]*p for _ in range(p)]
        for i, group in enumerate(groups):
            if mask >> i & 1:
                for port in group:
                    j = U[port].index(1)
                    delta[j] = axpy(delta[j], 1, V[port])
        assert len(extend(delta)) >= mask.bit_count()+1

    def polynomial(point):
        M = [row.copy() for row in A]
        for t, group in zip(point, groups):
            for port in group:
                j = U[port].index(1)
                M[j] = axpy(M[j], t, V[port])
        return det(M)

    # Test that every singleton has a genuine formal linear term by
    # comparing three evaluations to a quadratic with no linear term.
    rng = Random(32 + length)
    for i in range(h):
        for _ in range(500):
            point = [rng.randrange(8) for _ in range(h)]
            values = []
            for t in (0, 1, alpha):
                point[i] = t
                values.append(polynomial(point))
            f0, f1, fa = values
            if (fa ^ f0) != MUL[MUL[alpha][alpha]][f1 ^ f0]:
                break
        else:
            raise AssertionError("no nonzero derivative detected")
    return K, groups, normalizer


def main():
    rng = Random(998142)
    comparisons = 0
    for sizes in [(2, 1, 2), (3, 2, 1), (2, 1, 2, 1)]:
        groups, p = [], 0
        for size in sizes:
            groups.append(list(range(p, p+size)))
            p += size
        for _ in range(2):
            K = [[rng.randrange(8) for _ in range(p)] for _ in range(p)]
            for face in product((-1, 0, 1), repeat=len(groups)):
                result, _ = branch_count(K, groups, 2, face)
                assert result == brute(K, groups, 2, face)
                comparisons += 1
    widths = []
    for length in (2, 3):
        K, groups, normalizer = implication_cycle(length)
        h = len(groups)
        for i in range(h+1):
            face = [-1]*h
            if i < h:
                face[i] = 1
            result, width = branch_count(K, groups, 2, face)
            assert MUL[normalizer][result] == 1
            widths.append(width)
        result, _ = branch_count(K, groups, 2, [0] + [-1]*(h-1))
        assert not result
    for length in (3, 5):
        K, groups, normalizer = implication_cycle(length, both=True)
        for i in range(len(groups)):
            for j in range(i, len(groups)):
                ports = {x for group in groups[i:j+1] for x in group}
                assert len(spaces(K, ports)[1]) <= 20
        if length == 3:
            value, _ = branch_count(K, groups, 2, [-1]*len(groups))
            assert MUL[normalizer][value] == 1
    print(f"{comparisons} exact GF(8) face comparisons; implication cycles recovered "
          f"all {5+7} guards; sampled maximum branch width {max(widths)}; "
          "158 direction ranks and 12 nonzero derivatives; trimmed cycle ranks 4 and 6.")


if __name__ == "__main__":
    main()
