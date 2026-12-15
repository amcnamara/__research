"""Compare signed cycle witnesses with uniform choices and two changes."""

from itertools import product

import finding_a_cover_by_one_ternary_equation_per_square as f
from a_prescribed_colour_requiring_many_changes_of_square_line import cut, hard
from checking_the_signed_ternary_square_witness import (
    C,
    I,
    Random,
    printed_rows,
    transformed,
)
from counting_the_zero_indicator_on_an_opened_ternary_arc import circulant
from extending_a_prescribed_ternary_colour_along_opposite_pairs import read
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions


def grid(k):
    m = 3 * k
    T = []

    def emit(u, v, p):
        e = len(T) // 3
        T.extend((3 * u + i, 3 * v + p[i], e) for i in range(3))

    for i in range(m):
        for j in range(2):
            emit(2 * i + j, 2 * (m + (i - j) % m) + j, [(x - j) % 3 for x in range(3)])
    for i in range(m):
        for j in range(2):
            emit(
                2 * (m + i) + j,
                2 * ((i + (j + 1) * k) % m) + j,
                [(j + (1 - 2 * j) * (x - 2 * j)) % 3 for x in range(3)],
            )
    for v in range(2 * m):
        for i, j in product(range(2), repeat=2):
            emit(2 * v + i, 2 * v + j, C if i == j == 0 else I)
    return T


def wide(r):
    """Two permutation covers on three sheets, with a local interval."""
    assert r >= 3
    k = 19 + r * r
    U = {i: i for i in range(19)}
    V = {i: i + 1 for i in range(18)}

    # Place the interval on the arc from the last grid point in this
    # sheet to the first row in the next sheet.
    def node(x, y):
        return 19 + (x % r) * r + y % r

    V[18] = node(1, 0)
    for x, y in product(range(r), repeat=2):
        i = node(x, y)
        U[i] = node(x + 1, y)
        V[i] = node(x + 1 + int(y == r - 1), y + 1)
    seam = node(r - 1, r - 1)
    V[seam] = 0
    assert sorted(U.values()) == sorted(V.values()) == list(range(k))
    T = grid(k)
    for layer in range(3):
        for i in range(k):
            for j, G in enumerate([U, V]):
                t = (layer + int(j == 1 and i == seam)) % 3
                e = 2 * (k * t + G[i]) + j
                for c in range(3):
                    x, y, a = T[3 * e + c]
                    T[3 * e + c] = x, 3 * (2 * (3 * k + k * layer + i) + j) + y % 3, a
    return T


def minors(E, D, pin):
    # Solve symbolically with arbitrary outgoing half-differences z.
    # Bit j holds z_j; bit n+j holds the mean at j.
    n = len(D)
    R = list(f.port_rows(E, D))
    tail = {
        e: (i, j) for i, (_, P, _) in enumerate(D) for j, e in enumerate(P) if j >= 2
    }
    head = {e: i for i, (_, P, _) in enumerate(D) for e in P[:2]}
    assert len({frozenset((i, head[e])) for e, (i, _) in tail.items()}) == 2 * n
    assert (
        len(cut.components(n, {e: (i, head[e]) for e, (i, _) in tail.items()})[0]) == 1
    )
    B = {}
    incoming = []
    for i, (_, P, _) in enumerate(D):
        pair = []
        for b, e in enumerate(P[:2]):
            j, k = tail[e]
            s = f.value(R[i][b], f.L(e + 1)) * f.value(R[j][k], f.L(e + 1))
            pair.append(f.plus(f.L(n + j, s), f.L(j, s * (1 if k == 2 else -1))))
        incoming.append(pair[0])
        assert f.add(B, f.total(*pair, f.L(n + i))) >= n

    # In this use of f.reduce_row the low bits must remain unevaluated.
    def sub(row):
        j, t = f.reduce_row(B, row)
        assert j < n
        return t

    Q = [sub(f.plus(x, f.L(n + i, -1))) for i, x in enumerate(incoming)]
    i, b = tail[pin]
    out = sub(f.plus(f.L(n + i), f.L(i, 1 if b == 2 else -1)))
    # For an input difference vector d the output z equals Q^T d.
    z = [f.L(i) for i in range(n)]
    assert all(
        f.value(q, p) == int(i == j) for i, q in enumerate(Q) for j, p in enumerate(Q)
    )
    pertinent = [i for i in range(n) if f.value(out, z[i]) or f.value(out, Q[i])]
    assert pertinent
    for i in pertinent:
        assert f.value(Q[i], z[i])
        for j in range(n):
            if i == j:
                continue
            det = f.value(Q[i], z[i]) * f.value(Q[j], z[j]) - f.value(
                Q[i], z[j]
            ) * f.value(Q[j], z[i])
            # Only j that can cancel i matter when the other diagonal is 0.
            assert det % 3 or (not f.value(Q[i], z[j]) and not f.value(Q[j], z[i]))
    return len(pertinent)


def trial(T, seed, indices):
    M, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
    L = []
    for i in indices:
        log = []
        W = read(M, K[i], log)
        L.append((K[i], W is not None, log[-1]))
    print(seed, len(M), L, flush=True)
    return M, K, L


def run():
    for seed in (37, 38):
        M, K, L = trial(hard(1), seed, (118, 121, 124))
        for i, (lit, yes, entry) in enumerate(L):
            assert yes
            if i < 2:
                assert entry[1] == 2 and cut.read(M, lit) is None
                assert read(M, lit, budget=1) is None
            else:
                assert cut.read(M, lit)
        for n in (6, 9, 12):
            M, K, L = trial(circulant(n, (-1, 0)), seed, (10, 13))
            for lit, yes, entry in L:
                assert not yes and cut.read(M, lit)
                if n == 6:
                    assert read(M, lit, budget=4)
        for control in (grid(7), grid(8), grid(11), wide(3), wide(5), wide(9)):
            i = 166 if len(control) > 1200 else 4
            M, K, L = trial(control, seed, (i,))
            assert L[0][1] and L[0][2] == (
                "word",
                0,
                len(control) // 18,
                len(control) // 18,
            )
            if i == 4:
                assert cut.read(M, K[i]) is None
            model = f.RainbowSource(M)
            rare = {
                s.sites[b.bit_length() - 1] * (-1 if m & b else 1): j
                for j, (s, (b, m)) in enumerate(zip(model.source.cores, model.local))
            }
            sides, E = f.identify(model.triples, parallel=True)
            [cells] = partitions(sides, E)
            count, D = frames(E, cells)
            assert count == 1
            [pin] = [e for e, (_, _, P) in enumerate(E) if rare[K[i]] in P.values()]
            print("relevant", minors(E, D, pin), flush=True)


if __name__ == "__main__":
    run()
