"""Binary Gaussian periods, small-syndrome radius, and weighted group determinants."""

from itertools import combinations
from random import Random

from contracting_shared_planes_of_rank_three_guards import Exterior
from isolated_words_from_private_linear_fibers import apply, basis, combine, invertible, kernel
from learning_pfaffian_signs_on_actual_matchings import inv8, mul8


def table(M, x):
    take = [i for i in range(len(M)) if x >> i & 1]
    return invertible([sum(((M[i] >> j) & 1) << k for k, j in enumerate(take)) for i in take])


def periods(M):
    n = len(M)
    W = [row ^ (1 << i) for i, row in enumerate(M)]
    return kernel([a & b for i, a in enumerate(W) for b in W[i:]], n)


def solve_span(gens, target):
    pivots = {}
    for i, v in enumerate(gens):
        word = 1 << i
        while v:
            p = v & -v
            if p not in pivots:
                pivots[p] = (v, word)
                break
            v ^= pivots[p][0]
            word ^= pivots[p][1]
    sol = 0
    while target:
        p = target & -target
        if p not in pivots:
            return None
        v, word = pivots[p]
        target ^= v
        sol ^= word
    return sol


def quotient(H, P):
    return kernel([apply(H, p) for p in P], len(H))


def regular_det(ring, matrix, t):
    n = len(matrix)
    A = [row.copy() for row in matrix]
    for i in range(n):
        A[i][i] = ring.add(A[i][i], ring.scalar(t))
    value = ring.scalar(1)
    for i in range(n):
        pivot = next((j for j in range(i, n) if A[j][i][0]), None)
        if pivot is None:
            return None
        A[i], A[pivot] = A[pivot], A[i]
        d = A[i][i]
        value = ring.mul(value, d)
        inv = ring.scale(inv8(mul8(d[0], d[0])), d)
        for j in range(i+1, n):
            scale = ring.mul(inv, A[j][i])
            if scale != ring.zero:
                for k in range(i+1, n):
                    A[j][k] = ring.add(A[j][k], ring.mul(scale, A[i][k]))
    return value


def determinant(ring, A):
    initial = regular_det(ring, A, 0)
    if initial is not None:
        return initial
    points = []
    for t in range(1, 256):
        value = regular_det(ring, A, t)
        if value is not None:
            points.append((t, value))
        if len(points) == len(A)+1:
            break
    assert len(points) == len(A)+1
    result = ring.zero
    for t, value in points:
        w = 1
        for s, _ in points:
            if s != t:
                w = mul8(w, mul8(s, inv8(t ^ s)))
        result = ring.add(result, ring.scale(w, value))
    return result


def weighted(M, cols, r, target, weights, pins):
    ring = Exterior(r)
    A = []
    for i, row in enumerate(M):
        selected = tuple(weights[i] if a & cols[i] == a else 0 for a in range(1 << r))
        line = [selected if pins[i] != 0 and row >> j & 1 else ring.zero for j in range(len(M))]
        if pins[i] != 1:
            line[i] = ring.add(line[i], ring.scalar(1))
        A.append(line)
    result = 0
    for a, v in enumerate(determinant(ring, A)):
        if target & a == target:
            result ^= v
    return result


def exhaustive():
    rng = Random(184361)
    tests = counts = 0
    for n in range(2, 7):
        for case in range(14):
            M = [0]*n
            for i in range(n):
                for j in range(i, n):
                    if rng.randrange(2):
                        M[i] |= 1 << j
                        M[j] |= 1 << i
            P = periods(M)
            supp = {x for x in range(1 << n) if table(M, x)}
            assert {combine(P, x) for x in range(1 << len(P))} == {
                p for p in range(1 << n) if all((x ^ p) in supp for x in supp)}
            H = basis([rng.randrange(1 << n) for _ in range(3)])
            Q = quotient(H, P)
            cols = [apply(Q, apply(H, 1 << i)) for i in range(n)]
            for b in range(1 << len(H)):
                actual = [x for x in supp if apply(H, x) == b]
                candidates = [x for x in supp if apply(Q, apply(H, x) ^ b) == 0]
                assert bool(actual) == bool(candidates)
                for w in supp:
                    if actual:
                        assert min((x^w).bit_count() for x in candidates) <= 2*len(Q)
                if actual:
                    x = candidates[0]
                    coeff = solve_span([apply(H, p) for p in P], apply(H, x)^b)
                    assert (x ^ combine(P, coeff)) in actual
                tests += 1
            if case < 3:
                weights = [rng.randrange(1, 256) for _ in range(n)]
                pins = [rng.choice((-1, -1, 0, 1)) for _ in M]
                for target in range(1 << len(Q)):
                    truth = 0
                    for x in supp:
                        if combine(cols, x) != target or any(
                                b >= 0 and b != (x >> i & 1) for i, b in enumerate(pins)):
                            continue
                        val = 1
                        for i, t in enumerate(weights):
                            if x >> i & 1:
                                val = mul8(val, t)
                        truth ^= val
                    assert weighted(M, cols, len(Q), target, weights, pins) == truth
                    counts += 1
    return tests, counts


def bank(k):
    n = 3*k
    cols = []
    for i in range(k):
        a, b, c = [1 << ((i+j) % k) for j in range(3)]
        cols.extend([b, a^b, a^b^c])
    H = [sum(((v >> j)&1) << i for i, v in enumerate(cols)) for j in range(k)]
    w = sum(1 << (3*i+2) for i in range(k))

    def passes(x):
        return all(((x >> (3*i)) ^ (x >> (3*i+1))) & 1 or x >> (3*i+2) & 1
                   for i in range(k))

    d = [int(passes(w ^ (1 << i))) for i in range(n)]
    M = [d[i] << i for i in range(n)]
    for i, j in combinations(range(n), 2):
        if int(passes(w ^ (1 << i) ^ (1 << j))) ^ (d[i] & d[j]):
            M[i] |= 1 << j
            M[j] |= 1 << i
    P = periods(M)
    assert len(P) == k and len(quotient(H, P)) == 0
    assert len(set(cols)) == n and all(cols)
    for b in range(1 << k):
        coeff = solve_span([apply(H, p) for p in P], b ^ apply(H, w))
        x = w ^ combine(P, coeff)
        assert passes(x) and apply(H, x) == b
    # One extra syndrome: parity of c must be odd, giving even positive support.
    H.append(w)
    Q = quotient(H, P)
    assert len(Q) == 1
    residual = [apply(Q, apply(H, 1 << i)) for i in range(n)]
    target = 1 << k
    b = apply(Q, target ^ apply(H, w))
    rng = Random(26191)
    pins = [-1]*n
    weights = [rng.randrange(1, 256) for _ in range(n)]
    assert weighted(M, residual, 1, b, [1]*n, pins) == 0
    assert weighted(M, residual, 1, b, weights, pins)
    for i in range(n):
        pins[i] = 0
        if not weighted(M, residual, 1, b, weights, pins):
            pins[i] = 1
    x = w ^ sum(v << i for i, v in enumerate(pins))
    coeff = solve_span([apply(H, p) for p in P], target ^ apply(H, x))
    x ^= combine(P, coeff)
    assert passes(x) and apply(H, x) == target
    return 1 << k


if __name__ == "__main__":
    tests, counts = exhaustive()
    instances = bank(6)
    r = 3
    paths = [row << (3*i) for i in range(r) for row in (2, 5, 2)]
    checks = [1 << (3*i) for i in range(r)]
    assert not periods(paths)
    accepted = [x for x in range(1 << (3*r)) if apply(checks, x) == (1 << r)-1 and table(paths, x)]
    assert len(accepted) == 1 and accepted[0].bit_count() == 2*r
    print(f"{tests} support/radius checks, {counts} exact weighted syndrome counts, "
          f"{instances} high-dimensional lifts, one even-support weighted recovery and "
          "a sharp radius-six instance without periods.")
