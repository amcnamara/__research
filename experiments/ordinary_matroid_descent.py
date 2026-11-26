"""Finite checks for one-row matroid lifts and modular basis counts."""
from itertools import combinations, permutations, product
from random import Random


def subsets(n):
    for k in range(n+1):
        yield from combinations(range(n), k)


def mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return value


def rank(columns):
    pivots = {}
    for column in columns:
        row = list(column)
        for i in sorted(pivots):
            factor = row[i]
            row = [a ^ mul(factor, b) for a, b in zip(row, pivots[i])]
        if not any(row):
            continue
        i = next(i for i, a in enumerate(row) if a)
        pivots[i] = [mul(x, mul(row[i], row[i])) for x in row]
    return len(pivots)


def det4(columns):
    r = len(columns)
    result = 0
    for p in permutations(range(r)):
        term = 1
        for i, j in enumerate(p):
            term = mul(term, columns[j][i])
        result ^= term
    return result


def detz(columns):
    r = len(columns)
    total = 0
    for p in permutations(range(r)):
        sign = (-1) ** sum(p[i] > p[j] for i in range(r) for j in range(i+1, r))
        for i, j in enumerate(p):
            sign *= columns[j][i]
        total += sign
    return total


def test_rooted(rng):
    systems = bases = 0
    for r in (1, 2, 3):
        n = r+4
        for _ in range(45):
            A = [tuple(int(i == j) for i in range(r)) for j in range(r)]
            A.extend(tuple(rng.randrange(4) for _ in range(r)) for _ in range(n-r))
            u = tuple(rng.randrange(4) for _ in range(r))
            v = [0]*r + [rng.randrange(4) for _ in range(n-r)]
            B = [tuple(x ^ mul(y, t) for x, y in zip(col, u)) for col, t in zip(A, v)]
            lifted = [col + (t,) for col, t in zip(A, v)]
            p, q = (0,)*r + (1,), u + (1,)
            direct = False
            for I in combinations(range(n), r):
                for matrix in (A, B):
                    cols = [matrix[i] for i in I]
                    d = det4(cols)
                    assert mul(d, mul(d, d)) == int(rank(cols) == r)
                direct |= bool(det4([B[i] for i in I])) and not det4([A[i] for i in I])
                bases += 1
            def separating(I):
                columns = [lifted[i] for i in I]
                h = rank(columns)
                return rank(columns + [p]) == h and rank(columns + [q]) > h
            assert bool(direct) == any(separating(I) for I in subsets(n))
            systems += 1
    return systems, bases


def test_modular(rng):
    cases = 0
    for r in (2, 3, 4):
        for _ in range(24):
            n = r+3
            U = [[rng.randrange(2) for _ in range(r)] for _ in range(n)]
            Ds = [[[rng.randrange(-3, 4) for _ in range(r)] for _ in range(n)] for _ in range(3)]
            first, second = rng.randrange(-4, 5), rng.randrange(-4, 5)
            weights = [first, second, 1-first-second]
            lifts = [[[x + 2*y for x, y in zip(col, dc)] for col, dc in zip(U, D)] for D in Ds]
            effective = [[U[j][i]+2*sum(w*D[j][i] for w, D in zip(weights, Ds))
                          for i in range(r)] for j in range(n)]
            for I in combinations(range(n), r):
                squares = [detz([matrix[i] for i in I])**2 for matrix in lifts]
                wanted = detz([U[i] for i in I]) % 2
                assert all(z % 4 == wanted for z in squares)
                assert sum(w*z for w, z in zip(weights, squares)) % 8 == detz([effective[i] for i in I])**2 % 8
                cases += 1
    return cases


def test_fano():
    # Binary rank-three Fano in fundamental representation, with 9 signs.
    support = [(1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
    ones = [(j, i) for j, column in enumerate(support) for i, value in enumerate(column) if value]
    cases = 0
    for signs in product((1, -1), repeat=len(ones)):
        signed = [list(col) for col in support]
        for (j, i), z in zip(ones, signs):
            signed[j][i] = z
        def obstructed():
            for d in (2, 3):
                for I in combinations(range(3), d):
                    for J in combinations(range(4), d):
                        if detz([[signed[j][i] for i in I] for j in J]) % 4 == 2:
                            return True
            return False
        assert obstructed()
        cases += 1
    return cases


if __name__ == '__main__':
    rng = Random(3904)
    print('Quaternary rank-one pairs and checked basis subsets:', test_rooted(rng))
    print('Binary coefficient and effective-lift checks:', test_modular(rng))
    print('Fano signings with squared-Gram obstruction:', test_fano())
