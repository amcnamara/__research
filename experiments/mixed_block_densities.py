"""Exact finite checks of the shears, uniformity inequality and four-term signs."""
from fractions import Fraction
from itertools import combinations, product
from random import Random

from paired_grassmann_weights import rank


def quadratic_polar(x, y, pairs):
    return sum(((x >> a) & (y >> b) & 1) ^ ((x >> b) & (y >> a) & 1)
               for a, b in pairs) % 2


def test_shear():
    # Every nonzero quadratic polar form in 2 rows and at most two Y columns.
    # For each use one actual 2 x 2 nonsingular minor, then enumerate its 4
    # independent sampled vectors and compare the observed success rate with the rank-two bound.
    checks = 0
    for n, ell in ((2, 1), (2, 2)):
        cells = n * ell
        pairs_all = list(combinations(range(cells), 2))
        for mask in range(1, 1 << len(pairs_all)):
            pairs = [p for i, p in enumerate(pairs_all) if mask >> i & 1]
            c, d = pairs[0]
            positions = [c // n, d // n, c // n, d // n]
            successes = 0
            for samples in product(range(1 << n), repeat=4):
                t = [v << (n * k) for v, k in zip(samples, positions)]
                minor = [sum(quadratic_polar(t[i], t[2 + b], pairs) << i
                             for i in range(2)) for b in range(2)]
                successes += rank(minor) == 2
            assert successes * 16 >= (1 << n) ** 4
            checks += 1
    # Evaluate the entire shear transformation, including X/Y cross terms.
    rng = Random(78453)
    n, ell, source = 2, 2, 2
    for _ in range(64):
        pairs = [p for p in combinations(range(n * (source + ell)), 2) if rng.randrange(2)]
        X = [rng.randrange(1 << n) for _ in range(source)]
        Y = [rng.randrange(1 << n) for _ in range(ell)]
        original = sum(v << (n * i) for i, v in enumerate(X + Y))
        def delta(g):
            return xor_all(
                X[i] << (n * (source + k)) for k in range(ell) for i in range(source)
                if g >> (k * source + i) & 1)
        def phase(w):
            return sum((w >> a) & (w >> b) & 1 for a, b in pairs) % 2
        pullback = [sum(quadratic_polar(delta(1 << i), delta(1 << j), pairs) << i
                        for i in range(ell * source)) for j in range(ell * source)]
        value = Fraction(sum((-1)**phase(original ^ delta(g))
                             for g in range(1 << (ell * source))), 1 << (ell * source))
        assert value * value <= Fraction(1, 1 << rank(pullback))
        checks += 1
    return checks


def xor_all(values):
    answer = 0
    for value in values:
        answer ^= value
    return answer


def u3_eighth(values):
    n = len(values)
    return sum(sum(values[x] * values[x ^ a] * values[x ^ b] * values[x ^ a ^ b]
                   for x in range(n))**2 for a in range(n) for b in range(n)) / n**4


def test_decoupling():
    # For each A choose the slope and prefactor maximizing the left side.
    tests = 0
    group = range(4)
    phases = [[(-1)**((x & k).bit_count() % 2) for x in group] for k in group]
    funcs = list(product((Fraction(-1), Fraction(1)), repeat=4))
    funcs.extend(tuple((v - sum(row) / len(row)) / 2 for v in row) for row in funcs[:16])
    uniform = [u3_eighth(row) for row in funcs]
    for i, f in enumerate(funcs):
        for j, g in enumerate(funcs):
            best = sum(max(abs(sum(f[x ^ a] * g[x] * phase[x] for x in group))
                           for phase in phases) for a in group) / 16
            assert best ** 8 <= uniform[i] * uniform[j]
            tests += 1
    return tests


def eval_rest(columns, H, table, m):
    n = len(columns) + m
    return xor_all(int(rank(columns + [H[2*i + (z >> i & 1)] for i in range(m)]) == n)
                   for z in range(1 << m) if table >> z & 1)


def test_four_terms():
    rng = Random(12254449)
    tested = 0
    for m, j in ((0, 3), (0, 4), (1, 3), (2, 3), (2, 4), (3, 5)):
        n = m + j
        for _ in range(40):
            H = [rng.randrange(1 << n) for _ in range(2*m)]
            X = [rng.randrange(1 << n) for _ in range(j)]
            Y = [rng.randrange(1 << n) for _ in range(j)]
            A = [x ^ y for x, y in zip(X, Y)]
            c, d, a, b = [rng.randrange(1 << (1 << m)) for _ in range(4)]
            direct = 0
            for s in range(1 << j):
                table = c ^ (d if s.bit_count() % 2 else 0)
                table ^= (a if s == 0 else 0) ^ (b if s+1 == 1 << j else 0)
                direct ^= eval_rest([Y[i] if s >> i & 1 else X[i] for i in range(j)], H, table, m)
            def linear(B):
                return xor_all(eval_rest(A[:i] + [col] + A[i+1:], H, d, m)
                               for i, col in enumerate(B))
            actual = (eval_rest(X, H, a, m) ^ eval_rest(Y, H, b, m)
                      ^ eval_rest(A, H, c, m) ^ linear(Y))
            assert actual == direct
            Z = [rng.randrange(1 << n) for _ in range(j)]
            assert (linear(Y) ^ linear(Z)) == linear([x ^ z for x, z in zip(Y, Z)])
            sheared = [X[0] ^ X[1]] + X[1:]
            assert eval_rest(sheared, H, a, m) == eval_rest(X, H, a, m)
            tested += 1
    return tested


if __name__ == "__main__":
    print("Sampled polar minor and Gauss bounds on shears:", test_shear())
    print("Exact weighted decoupling inequalities, including centered functions:", test_decoupling())
    print("Mixed truth tensors, derivative linearity and basis invariance:", test_four_terms())
