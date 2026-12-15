"""Actual affine hull, direct enumerations and original signed clauses."""

from collections import Counter
from itertools import product
from random import Random

from checking_the_actual_prefixes_on_a_single_alternating_tour import (
    Field,
    Selector,
    calls,
    controls,
    force,
    packet,
    printed_rows,
    probe,
    score,
    slots,
    span,
    transformed,
)
from finding_a_cover_by_one_ternary_equation_per_square import STATES
from looking_for_a_visible_kernel_in_one_ternary_basis import read as basis
from reading_a_ternary_arc_when_two_negative_links_cancel import cross, crossed
from reading_a_ternary_arc_without_a_common_centre import affine, read
from reading_a_ternary_arc_without_a_common_centre import solve as table
from reading_a_ternary_sum_along_a_cycle_of_short_and_long_links import manifest
from testing_the_actual_affine_values_on_two_step_links import (
    chart,
    fluxes,
    image,
    solve,
    word,
)


def truth(n, G):
    # Independent enumeration of the unshifted tail readings, fixing b_0.
    A = [G[2 * i] for i in range(n)]
    B = [G[2 * i + 1] for i in range(n)]
    for d in product(range(3), repeat=n - 1):
        b = (0, *d)
        for t in range(3):
            a = [(t - b[0] - b[-1]) % 3]
            for j in range(1, n):
                a.append((a[j - 1] + A[j - 1] + b[j - 2] + B[j - 2] - b[j]) % 3)
            if all(
                (a[i - 1] + A[i - 1] - b[i - 2] - B[i - 2]) % 3 == 0 or a[i] == b[i]
                for i in range(n)
            ):
                yield tuple(k for row in zip(a, b) for k in row)


def ordinary(n, r):
    return {i: int(i in (0, 1, 2 * r + 1)) for i in range(2 * n)}


def shifted(n):
    return {i: (1, -1)[i] if i < 2 else 0 for i in range(2 * n)}


def order(n):
    return [(2 * i, 2 * i + 1) for i in range(n)]


def free_slot(U, G, j, i):
    n = len(U)
    c = [int(x <= j) for x in range(n)]
    # The collisions immediately before or just after the adjacent pair suffice.
    for s in ((i - 1) % n, (i + 2) % n):
        t = c[s]
        T, L, R = chart(U, G, t)
        assert L[s] == R[s - 1]
        words = []
        for a in (i, (i + 1) % n):
            u = [0] * n
            h = (s + 1) % n
            while h != a:
                u[h] = (c[h] - t) % 3
                h = (h + 1) % n
            u[a] = (sum(T) - sum(u)) % 3
            d = [(x - y) % 3 for x, y in zip(u, T)]
            X = word(U, G, T, d)
            words.append((d, X))
        if words[0][0] != words[1][0]:
            assert {l for l in range(n) if words[0][0][l] != words[1][0][l]} == {
                i,
                (i + 1) % n,
            }
            return [W for _, W in words]
    return []


def hull(n, r):
    G = ordinary(n, r) if r else shifted(n)
    U = order(n)
    W = []
    lost = []
    for i in range(n):
        D = free_slot(U, G, r, i)
        if not D:
            lost.append(i)
        W.extend(D)
    assert len(lost) <= 1
    solutions = list(fluxes(U, G))
    assert {T[0] for T, _, _ in solutions} == {0, 1}
    W.extend(X for _, X, _ in solutions)
    # Fix one coordinate by translation. Rank n+1 with the affine unit.
    assert span({tuple(X[j] for j in range(2 * n)) + (1,) for X in W}) == n + 1
    return True


def small():
    rng = Random(1757)
    checks = 0
    for n in range(5, 9):
        U = order(n)
        for i in range(30):
            G = {j: rng.randrange(3) for j in range(2 * n - 1)}
            G[2 * n - 1] = -sum(G.values()) % 3
            V = list(truth(n, G))
            assert {T[0] for T, _, _ in fluxes(U, G)} == {
                (x[0] + x[1] + x[-1]) % 3 for x in V
            }
            for _ in range(10):
                c = {j: rng.randrange(3) for j in range(2 * n - 1)}
                c[2 * n - 1] = -sum(c.values()) % 3
                assert set(image(U, G, c)) == {
                    sum(v * x[i] for i, v in c.items()) % 3 for x in V
                }
                checks += 1
        for r in range(n - 1):
            G = ordinary(n, r) if r else shifted(n)
            V = list(truth(n, G))
            H = Counter((x[0] + x[1] + x[-1]) % 3 for x in V)
            assert set(H) == ({0, 1} if (r - 2 * n + 1) % 3 == 0 else {0, 1, 2})
            if n == 5 and r in (0, 3):
                print("counts", n, r, H, span({x + (1,) for x in V}))
    print("direct rows", checks)
    d = sum(
        hull(n, r)
        for n in range(5, 33)
        for r in range(n - 1)
        if (r - 2 * n + 1) % 3 == 0
    )
    print("affine hulls", d)


def control(n, r):
    A, g, h, e = manifest(n)
    B = crossed(A, g, h)
    T = cross(A, g, h)
    key = 2 * r + 1 if r else 0
    for i in range(3 * key, 3 * key + 3):
        a, b, l = T[i]
        T[i] = a, 3 * (b // 3) + (b + 1) % 3, l
    return B, T, e, key


def fixture(n, r, seed):
    _, T, e, _ = control(n, r)
    C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
    return C, K, e


def original(n, r, v):
    # Witness in supplied coordinates. The public callback is tested separately.
    B, T, e, key = control(n, r)
    G = ordinary(n, r) if r else shifted(n)
    W = solve(slots(manifest(n)[0]), G, e, 0, 1, (v - 1) % 3, [])
    if W is False:
        return
    t = (W[0] + W[1] + 1) % 3
    X = [(W[i] + t) % 3 for i in range(2 * n)]
    assert X[e] == v
    Y = [((-x if i < 2 else x) + int(i == key)) % 3 for i, x in enumerate(X)]
    label = [(x + 2 * (i % 2)) % 3 for i, x in enumerate(X)]
    for i in range(n):
        a, b = B[2 * i : 2 * i + 2]
        label.extend(STATES[Y[a], (Y[b] + 1) % 3, label[2 * i], label[2 * i + 1]])
    J = {3 * j + x for j, x in enumerate(label)}
    assert all({T[i][s] for i in J} == set(range(6 * n)) for s in range(3))
    return J


def supplied(C, K, J):
    W = {
        abs(l): int(((j - 1) // 3 in J) == ((j - 1) % 3 == 0)) ^ int(l < 0)
        for j, l in K.items()
    }
    assert score(C, W) == 0
    return W


def index(e, v):
    return 9 * e + 3 * ((v + 2) % 3) + 1


def public():
    markers = []
    counts = Counter()
    for n in (5, 6, 7, 8, 9, 17, 129):
        for r in ((2 * n - 2) % 3 + 1, 0):
            B, T, e, k = control(n, r)
            assert T == affine(B, (0, 1), {k: 1})
            for seed in (37, 38):
                C, K, _ = fixture(n, r, seed)
                labels = [K[index(e, v)] for v in range(3)]
                expected = [bool(v or (r - 2 * n + 1) % 3) for v in range(3)]
                for v, key in enumerate(labels):
                    log = []
                    W = read(C, key, log, backend=solve)
                    assert W is not None and bool(W) == expected[v]
                    assert log[1][0] == "flux"
                    J = original(n, r, v)
                    assert bool(J) == bool(W)
                    if W:
                        assert score(C, W) == 0
                        V = supplied(C, K, J)
                        assert V[abs(key)] == int(key > 0)
                        for U in (V, W):
                            Z = U | {len(U) + 1: 0, len(U) + 2: 0}
                            assert score(force(C, key), Z) == 0
                        if v == 1 and n == 8 and r:
                            assert [score(force(C, l), Z) for l in labels] == [1, 0, 1]
                            D = Selector(Z, force(C, key), seed - 37)
                            i = 2 * len(Z)
                            assert D.variables[i : i + 2] == bytes(
                                (38 - seed, seed - 37)
                            )
                            probe(Field(D.Q), D)
                            markers.append(D.variables[i + 1])
                    counts["actual", bool(W)] += 1
                    if n <= 17:
                        V = basis(C, key, [])
                        assert V is None or bool(V) == bool(W)
                        counts["initial", "outside" if V is None else bool(V)] += 1
                        if n >= 8 and not W:
                            assert V is None
                        if v == 0:
                            log = []
                            D = read(C, key, log, backend=table)
                            assert D is None or bool(D) == bool(W)
                            counts[
                                "width", log[-1][1] if D is not None else "outside"
                            ] += 1
                print("signed", n, r, seed, len(C), labels, expected, flush=True)
    print("decisions", counts)
    calls(packet(), markers)


if __name__ == "__main__":
    controls()
    small()
    public()
