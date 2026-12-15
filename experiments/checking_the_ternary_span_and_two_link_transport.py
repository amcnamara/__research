"""Independent rank and conservation checks of the consecutive-step construction."""

from collections import Counter
from itertools import combinations
from random import Random

from checking_translated_intervals_on_the_old_ternary_readings import CASE
from extending_a_prescribed_ternary_colour_along_opposite_pairs import ALLOWED
from reading_a_ternary_arc_when_two_negative_links_cancel import crossed, reversals
from separating_two_arcs_by_a_centred_ternary_change import MISS, trivial
from spanning_ternary_flows_on_a_single_circulant_tour import basis, measurement, order


def graph(n, d):
    return [t for i in range(n) for t in (2 * ((i - d) % n), 2 * ((i - d + 1) % n) + 1)]


def ports(A):
    return [tuple(A[j : j + 2]) + (j, j + 1) for j in range(0, len(A), 2)]


def rank(words, m):
    B = {}
    for X in words:
        v = [X[i] for i in range(m)]
        for i in range(m):
            a = v[i]
            if a:
                if i not in B:
                    B[i] = [x * a % 3 for x in v]
                    break
                v = [(x - a * y) % 3 for x, y in zip(v, B[i])]
    return len(B)


def legal(P, X):
    return all(tuple(X[j] for j in R) in ALLOWED for R in P)


def exact(P, X):
    R = [R for R in P if not all(i in X for i in R)]
    if not R:
        if legal(P, X):
            yield X
        return
    row = max(R, key=lambda r: sum(i in X for i in r))
    for vals in ALLOWED:
        if all(X.get(i, x) == x for i, x in zip(row, vals)):
            yield from exact(P, X | dict(zip(row, vals)))


def transport(A, g, h, e):
    B = crossed(A, g, h)
    P = ports(A)
    R = ports(B)
    S = {j: 1 + (j in (g, h)) for j in B}
    candidates = {tuple(sorted((u, v))) for u, v, _ in reversals(R, S)}
    assert tuple(sorted((g, h))) in candidates
    T = list(exact(P, {g: 0}))
    counts = Counter()
    for X in T:
        Y = {j: (x + X[h]) % 3 for j, x in X.items()}
        assert (Y[g] + Y[h]) % 3 == 0
        assert all(
            (Y[x] * S[x] % 3, Y[y] * S[y] % 3, Y[z], Y[t]) in ALLOWED
            for x, y, z, t in R
        )
        assert all((Y[j] - Y[g]) % 3 == X[j] for j in X)
        counts[Y[e], Y[g]] += 1
    out = [[counts[x, y] for y in range(3)] for x in range(3)]
    print("transport", len(A) // 2, g, h, e, candidates, len(T), out)
    return out


def reversal_test(A):
    R = ports(A)
    n = len(R)
    index = range(len(A))
    for d in [0, 1, 2]:
        for Z in combinations(index, d):
            S = {j: 1 + (j in Z) for j in A}
            masks = set()
            for s in range(1 << n):
                masks.add(
                    frozenset(
                        j
                        for v, j in enumerate(A)
                        if ((s >> (v // 2)) ^ (s >> (j // 2)) ^ (j in Z)) & 1
                    )
                )
            out = {frozenset((g, h)) for g, h, _ in reversals(R, S)}
            assert out == (
                {x for x in masks if len(x) == 2}
                if min(map(len, masks)) == 2
                else set()
            )


def compare():
    assert rank([[1, 1], [1, 1]], 2) == 1
    assert rank([[1, 1], [1, 0]], 2) == 2
    rng = Random(6861)
    count = 0
    for n in range(7, 75):
        for d in range(3, (n - 1) // 2 + 1):
            A = graph(n, d)
            P = ports(A)
            rng.shuffle(P)
            if rng.randrange(2):
                P = [(z, t, x, y) for x, y, z, t in P]
            P = [tuple(rng.sample(R[:2], 2) + rng.sample(R[2:], 2)) for R in P]
            chart = order(P)
            assert chart and chart[0] == d
            W = list(basis(P, chart))
            assert len(W) == n + 1 and rank(W, 2 * n) == n + 1
            assert all(legal(P, X) for X in W)
            row = [(j, rng.randrange(3)) for j in A]
            x, y, z, t = P[0]
            flow = [(x, 1), (y, 1), (z, -1), (t, -1)]
            assert measurement(P, flow, 1) is False
            for tests in (row, [(j, 1) for j in rng.choices(A, k=3)], flow + [(x, 1)]):

                def val(X, tests=tests):
                    return sum(X[j] * w for j, w in tests) % 3

                hit = measurement(P, iter(tests), 2)
                first = next((X for X in W if val(X)), None)
                if first is None:
                    assert hit is False
                else:
                    assert hit == {j: a * 2 * val(first) % 3 for j, a in first.items()}
                    assert val(hit) == 2 and legal(P, hit)
            count += 1
    print("ranks", count)
    for n, d in [(8, 3), (17, 5), (25, 5), (33, 8), (80, 14)]:
        P = ports(graph(n, d))
        D, U = order(P)
        assert D == d
        # Test the last basis directions with explicit measurements.
        _, b = U[0]
        flux = [(b, 1)] + [(j, 1) for pair in U[1:d] for j in pair]
        hit = measurement(P, flux, 1, L := [])
        assert hit and L[-1][-1] == n
        if not n % 2:
            alt = [(j, (-1) ** i) for i, pair in enumerate(U) for j in pair]
            assert measurement(P, alt, 1, L := []) and L[-1][-1] == n - 1
    for n in range(11, 116, 8):
        A = graph(n, 3)
        assert trivial(crossed(A, 0, 4))
        y = [0, 2, 2] + [0, 2, 1, 1, 0, 1, 2, 2] * (n // 8)
        assert [(y[(i + 1) % n] + y[(i + 2) % n] - y[i]) % 3 for i in range(n)] == [
            1
        ] + [0] * (n - 1)
        q = [(y[i - 1] + y[i - 2] - y[i]) % 3 for i in range(n)]
        assert q == [1, 0, 0] + [1, 0, 1, 2, 2, 0, 2, 1] * (n // 8)
        assert all(q[i] * q[-i] % 3 != 1 for i in range(1, n))
    reversal_test(MISS)
    reversal_test(graph(7, 3))
    reversal_test([0, 1])
    reversal_test([2, 3, 0, 1])
    assert transport(MISS, 3, 4, 11)[1] == [0, 18, 0]
    assert transport(MISS, 3, 11, 11)[1] == [0, 0, 0]
    assert transport(CASE, 22, 5, 23)[1] == [32, 121, 23]


if __name__ == "__main__":
    compare()
