"""An alternating circuit around covers of a five-by-five torus."""

from choosing_a_ternary_arc_after_zeroing_an_alternating_circuit import (
    circuits,
    remove,
    f,
)
from separating_two_arcs_by_a_centred_ternary_change import trivial
from choosing_a_signed_arc_with_one_condition_on_six_terminals import (
    conditions,
    table,
    boundary,
)

FIRST = [
    15,
    24,
    4,
    11,
    6,
    19,
    8,
    3,
    10,
    31,
    12,
    1,
    14,
    17,
    16,
    23,
    18,
    9,
    20,
    27,
    0,
    25,
    2,
    7,
    26,
    29,
    28,
    21,
    30,
    33,
    32,
    5,
    22,
    13,
]
SECOND = [
    15,
    24,
    52,
    34,
    39,
    47,
    8,
    3,
    10,
    31,
    12,
    1,
    14,
    17,
    16,
    23,
    18,
    9,
    20,
    27,
    0,
    25,
    2,
    7,
    26,
    29,
    28,
    21,
    30,
    43,
    35,
    5,
    49,
    13,
    11,
    41,
    51,
    32,
    45,
    6,
    38,
    37,
    40,
    33,
    53,
    36,
    44,
    19,
    46,
    22,
    48,
    4,
    50,
    42,
]


def torus(h):
    assert h > 0
    Q = {19, 0, 17, 6, 20, 22}
    H = [4, 5, 16, 18, 21, 24]  # pairs of outgoing ends, directed to connectors
    V = [22, 0, 20, 6, 17, 19]
    E = []
    for i in range(25):
        j = 5 * (i // 5) + (i + 1) % 5
        w = int(i % 5 == 4)
        if i in H:
            assert i not in Q and j in Q
            u = 25 + H.index(i)
            E.extend(((i, u, 0), (j, u, -w)))
        elif i in V:
            assert i in Q and j not in Q
            u = 31 + V.index(i)
            E.extend(((u, i, 0), (u, j, w)))
        else:
            assert (i in Q) == (j in Q)
            E.append((j, i, -w) if i in Q else (i, j, w))
        E.append((i, (i + 5) % 25, h * int(i >= 20)))
    for a in range(6):
        E.extend(((25 + a, 31 + (a - 1) % 6, int(a == 0)), (25 + a, 31 + a, 0)))
    assert len(E) == 74 and sum(w for u, v, w in E) == 2 + 5 * h
    incoming = [[] for _ in range(37)]
    count = [0] * 37
    for u, v, w in E:
        incoming[v].append((2 * u + count[u], w))
        count[u] += 1
    assert set(count) == {2} and all(len(L) == 2 for L in incoming)
    A = [
        e + 74 * ((z - w) % (h * h))
        for z in range(h * h)
        for L in incoming
        for e, w in L
    ]
    assert sorted(A) == list(range(74 * h * h))
    return A


def ports(A):
    return [(A[i], A[i + 1], i, i + 1) for i in range(0, len(A), 2)]


def rank(A):
    B = {}
    for x, y, z, t in ports(A):
        f.add(B, f.total(f.L(x // 2), f.L(y // 2), f.L(z // 2)))
    return len(B)


def check():
    for h in [1, 3, 9]:
        A = torus(h)
        n = len(A) // 2
        assert rank(A) == n - 1
        P = ports(A)
        Z = {j for R in P if 25 <= (R[2] // 2) % 37 < 31 for j in R[2:]}
        assert Z in list(circuits(P)) and len(Z) == 12 * h * h
        if h <= 3:
            assert trivial(A)
        L = []
        assert remove(P, A[1], A[0], 1, L)
        print("cover", h, n, n - 1, L, flush=True)
    # Both orientations on either side of every two-vertex piece.
    P = ports(torus(1))
    counts = set()
    for k, i in enumerate(torus(1)):
        U = {k // 2, i // 2}
        rim, _ = boundary(P, U)
        T = table(P, U, rim)
        counts.add(len(T))
        assert not list(conditions(T, rim, [1 if t // 2 in U else -1 for t in rim]))
    print("neighbours", counts)


if __name__ == "__main__":
    check()
