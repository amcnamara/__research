"""Price sums of one-label corrections at the recovered mask in the second print.

The base field is F_101. All refusals also hold over its algebraic closure.
Sampled rows give outer bounds on the permitted corrections. Exact rank
pruning independently verifies that each claimed new step works.
"""

from collections import Counter
from itertools import combinations
from random import Random

from pricing_an_extra_label_on_a_measured_pfaffian import (
    base,
    chart,
    compact,
    exact,
    force,
    gram,
    insert,
    invneg,
    join,
    kind,
    matrix,
    null,
    p,
    pf6,
    pfaffian,
    probe,
    table,
    trial,
)


def first_two(M, rng):
    assert all(len(R) == 4 for R in trial(M, Random(61)).values())
    hist = Counter()
    kinds = {(0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0)}
    stats = Counter()
    stats["cancellations"] = []
    for i in range(len(M)):
        _, N = compact(M, i, join)
        Q = trial(N, rng)
        for j in range(len(N)):
            chosen = {}
            for (e, k), R in Q.items():
                if e == j:
                    assert len(R) >= 5 + (k is None)
                    for v in null(R):
                        chosen[tuple(v)] = k
            assert chosen.keys() <= kinds
            hist[len(chosen)] += 1
            if len(chosen) == 2:
                assert len(set(chosen.values())) == 2
                for v, k in chosen.items():
                    exact(N, j, [k], [(a + b) % p for a, b in zip(base, v)], stats)
                assert not stats["cancellations"]
                yield N, j
    assert hist == {0: 296, 1: 108, 2: 16}
    print("Second step", hist, stats, flush=True)


def nulls(piv, n):
    for f in range(n):
        if f in piv:
            continue
        x = [int(j == f) for j in range(n)]
        for j, r in reversed(list(piv.items())):
            x[j] = -sum(a * b for a, b in zip(r, x)) % p
        yield x


def coeff(U):
    """Concatenated responses at 1,2,3 to coefficients of t times the response."""
    out = []
    for x, y, z in zip(U[:6], U[6:12], U[12:]):
        c = (3 * z - 4 * y + x) * pow(2, -1, p) % p
        b = (2 * y - x - 3 * c) % p
        out.append(((x - b - c) % p, b, c))
    return [i for row in zip(*out) for i in row]


def together(R):
    A = {}
    for v in R.values():
        r = coeff(v)
        for t in range(3):
            insert(A, [0] * (6 * t) + r + [0] * (6 * (2 - t)))
    for v in nulls(A, 30):
        yield v[12:18]


def second(N, j, t):
    return compact(N, j, [1, t, 0, 0, pow(t, -1, p), 1])


def universal(N, j, rng):
    # The pivot factor and sampled Pfaffian must BOTH be restored to
    # interpolate in the original coordinates, independently of the pivot.
    stages = [second(N, j, t) for t in (1, 2, 3)]
    n = len(N) - 1
    keys = {
        (i, k): {} for i in range(n) for k in [None] + [b for b in range(n) if i != b]
    }
    checked = False
    for _ in range(32):
        z = [rng.randrange(1, p) for _ in range(n)]
        tables = []
        for factor, M in stages:
            X = matrix(M, z)
            Z = invneg(X)
            if Z is None:
                break
            top = factor * pfaffian(X) % p
            tables.append((top, gram(M, Z)))
        if len(tables) < 3:
            continue
        for (i, k), R in keys.items():
            if len(R) == 18:
                continue
            row = [x * val % p for val, G in tables for x in table(G, z, i, k)]
            if not checked and i == 0 and k in (None, 1):
                t = 43
                factor, B = second(N, j, t)
                A = coeff(row)
                assert [
                    (A[b] + t * A[b + 6] + t * t * A[b + 12]) % p for b in range(6)
                ] == [t * factor * x % p for x in probe(B, z, i, k)]
            insert(R, row)
        checked = True
    assert checked
    hist = Counter()
    for i in range(n):
        sp = {}
        for (e, k), R in keys.items():
            if e == i:
                for v in together(R):
                    insert(sp, v)
        A = list(sp.values())
        assert all(kind(v) == (0, 0) for v in A)
        assert not any(
            pf6([a + b for a, b in zip(v, u)]) for v, u in combinations(A, 2)
        )
        hist[len(sp)] += 1
    return hist


def test():
    M = chart(force((1, 2, 3), 2), 2)
    rng = Random(61)
    hist = Counter()
    for N, j in first_two(M, rng):
        hist += universal(N, j, rng)
    print("Third step", hist)
    assert hist == {0: 296, 1: 8}


if __name__ == "__main__":
    test()
