"""Weighted extension-field guards after finding a common symmetric presentation."""
from functools import reduce
from itertools import combinations
from operator import xor
from random import Random

from isolated_words_from_private_linear_fibers import kernel, random_invertible
from learning_pfaffian_signs_on_actual_matchings import inv8, mul8


def dot(xs, ys):
    return reduce(xor, (mul8(a, b) for a, b in zip(xs, ys)), 0)


def trans(a):
    return list(map(list, zip(*a)))


def mult(a, b):
    return [[dot(row, col) for col in trans(b)] for row in a]


def det(a):
    mat = [r[:] for r in a]
    value = 1
    for j in range(len(mat)):
        pivot = next((i for i in range(j, len(mat)) if mat[i][j]), None)
        if pivot is None:
            return 0
        mat[j], mat[pivot] = mat[pivot], mat[j]
        v = mat[j][j]
        value = mul8(value, v)
        for i in range(j+1, len(mat)):
            c = mul8(mat[i][j], inv8(v)) if mat[i][j] else 0
            if c:
                mat[i] = [x ^ mul8(c, y) for x, y in zip(mat[i], mat[j])]
    return value


def plus(a, b):
    return [[x ^ y for x, y in zip(r, s)] for r, s in zip(a, b)]


def matbits(rows, n):
    return [[r >> j & 1 for j in range(n)] for r in rows]


def hidden_form(matrices, rng):
    n = len(matrices[0])
    equations = []
    for mat in matrices:
        for a, b in combinations(range(n), 2):
            eq = 0
            for j in range(n):
                eq ^= mat[a][j] << (j*n+b)
                eq ^= mat[b][j] << (j*n+a)
            equations.append(eq)
    space = kernel(equations, n*n)
    for _ in range(40):
        coeff = [rng.randrange(256) for _ in space]
        form = [[reduce(xor, (c for c, s in zip(coeff, space) if s >> (i*n+j) & 1), 0)
                 for j in range(n)] for i in range(n)]
        if det(form):
            transformed = [mult(m, form) for m in matrices]
            assert all(m == trans(m) for m in transformed)
            return transformed, det(form)
    raise AssertionError('failed to find the planted symmetrizer')


def little_inverse(a):
    value = det(a)
    if len(a) == 1:
        return [[inv8(value)]]
    return [[mul8(inv8(value), c) for c in r] for r in [[a[1][1], a[0][1]], [a[1][0], a[0][0]]]]


def factors(h):
    n = len(h)
    for size in (2, 1):
        for rows in combinations(range(n), size):
            # A symmetric rank-r matrix has a nonsingular principal r-minor.
            minor = [[h[i][j] for j in rows] for i in rows]
            if det(minor):
                u = [[r[j] for j in rows] for r in h]
                m = little_inverse(minor)
                assert mult(mult(u, m), trans(u)) == h
                return u, m
    assert not any(any(r) for r in h)
    return [[] for _ in h], []


def weighted(base, groups, normalizer, weights):
    n = len(base)
    result = inv8(normalizer)
    upper = [r[:] for r in base]
    lower = []
    for (u, m), (a, b) in zip(groups, weights):
        if not m or not b:
            result = mul8(result, a ^ b if not m else a)
            continue
        mu = mul8(b, det(m))
        result = mul8(result, mu)
        if len(m) == 1:
            c = [[mul8(a ^ b, inv8(mu))]]
        else:
            c = little_inverse(m)
            v = mul8(a, inv8(mu))
            for _ in range(7):
                v = mul8(v, v)
            c[0][1] ^= v
            c[1][0] ^= v
        used = len(lower)
        for i, r in enumerate(upper):
            r.extend(u[i])
        for row in lower:
            row.extend([0]*len(c))
        lower.extend(col + [0]*used + row for col, row in zip(trans(u), c))
    return mul8(result, det(upper + lower))


def main():
    rng = Random(928321)
    queries = recovered = even = 0
    for n, k in [(3, 3), (5, 4)]:
        for repeat in range(15):
            base = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1):
                    base[i][j] = base[j][i] = rng.randrange(2)
            matrices = [base]
            for i in range(k):
                u = [[rng.randrange(2), rng.randrange(2)] for _ in range(n)]
                m = rng.choice([[[1, 0], [0, 0]], [[0, 1], [1, 0]], [[1, 0], [0, 1]], [[0, 0], [0, 0]]])
                matrices.append(mult(mult(u, m), trans(u)))
            left = matbits(random_invertible(rng, n), n)
            right = matbits(random_invertible(rng, n), n)
            raw = [mult(mult(left, m), right) for m in matrices]
            transformed, norm = hidden_form(raw, rng)
            groups = [factors(m) for m in transformed[1:]]
            def evaluate(wts):
                return weighted(transformed[0], groups, norm, wts)
            good = [g for g in range(1 << k)
                    if det(reduce(plus, (m for i, m in enumerate(raw[1:]) if g >> i & 1), raw[0]))]
            for j in range(10):
                wts = [(rng.randrange(256), rng.randrange(256) if j or i % 2 else 0) for i in range(k)]
                direct = reduce(xor, (reduce(mul8, (v[g >> i & 1] for i, v in enumerate(wts)), 1)
                                      for g in good), 0)
                assert evaluate(wts) == direct
                queries += 1
            if good:
                for attempt in range(25):
                    wts = [(1, rng.randrange(256)) for _ in range(k)]
                    if evaluate(wts):
                        break
                assert evaluate(wts)
                answer = 0
                for i in range(k):
                    wts[i] = (1, 0)
                    if not evaluate(wts):
                        wts[i] = (0, 1)
                        answer |= 1 << i
                        assert evaluate(wts)
                assert answer in good
                recovered += 1
                even += int(len(good) % 2 == 0)
    assert even > 0
    print(f"{queries} weighted sums in GF(256) with independently mixed equation/variable bases.")
    print(f"{recovered} nonsingular guards recovered, including {even} nonempty even-support instances.")


if __name__ == '__main__':
    main()
