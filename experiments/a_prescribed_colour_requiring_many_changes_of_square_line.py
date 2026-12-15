"""Two positive requests needing line changes on both sides of a centred series."""

from itertools import product

import choosing_signed_squares_on_both_sides_of_a_two_edge_cut as cut
import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_the_signed_ternary_square_witness import (
    C,
    I,
    Random,
    printed_rows,
    transformed,
)
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions


def hard(copies):
    A = [18, 4, 16, 19, 9, 0, 20, 8, 5, 12, 2, 15, 11, 21, 17, 3, 14, 13, 10, 6, 7, 1]
    sig = 2658099
    T = []

    def emit(u, v, p):
        e = len(T) // 3
        T.extend((3 * u + i, 3 * v + p[i], e) for i in range(3))

    for k in range(len(A)):
        j = A.index(k)
        emit(
            k + 22 * (copies - 1),
            j,
            [
                (j % 2 + (x - 2 * (k % 2)) * (1 - 2 * ((sig >> j) & 1))) % 3
                for x in range(3)
            ],
        )
    for q in range(copies - 1):
        for i in range(22):
            emit(22 * q + i, 22 * (q + 1) + i, C)
    for k in range(11 * copies):
        for i, j in product(range(2), repeat=2):
            emit(2 * k + i, 2 * k + j, C if i == j == 0 else I)
    return T


def compare(k):
    T = hard(k)
    R = len(T) // 3
    sides, E = f.identify(T)
    D = [Z for cells in partitions(sides, E) if (Z := frames(E, cells)[1])]
    assert len(D) == 1
    D = sorted(D[0], key=lambda z: min(z[1][2:]))
    assert [P[2] for _, P, _ in D] == list(range(0, k * 22, 2))
    rows = list(f.port_rows(E, D))
    base, lines = f.equations(rows)
    tail = {e: b for b, (_, P, _) in enumerate(D) for e in P[2:]}
    head = {e: b for b, (_, P, _) in enumerate(D) for e in P[:2]}
    blocks, _, _ = cut.components(len(D), {e: (tail[e], head[e]) for e in tail})
    assert len(blocks) == 1
    assert f.slope(sides, E, None) == 2 * len(D)
    if k == 1:
        sol = f.solution(base + lines)
        assert sol and f.value(f.L(14), sol) == 2
    # Inputs forced on all but 0,2,5. The same assignment of planes
    # extends to every inserted position of the corresponding series.
    mode = [lines[2 * i + int(i % 11 in (0, 2, 5))] for i in range(11 * k)]
    for seed in (37, 38):
        M, K = transformed(printed_rows(R, T), Random(seed))
        model = f.RainbowSource(M)
        rare = {
            s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
            for i, (s, (b, m)) in enumerate(zip(model.source.cores, model.local))
        }
        assert cut.read(M, K[124])
        for c in range(2):
            fixed = cut.fixed(13, c)
            if k == 1:
                assert not any(
                    f.solution(
                        base + [fixed] + [lines[2 * i + j] for i, j in enumerate(a)]
                    )
                    for a in cut.patterns(11, 9)
                )
            sol = f.solution(base + [fixed] + mode)
            assert sol
            J = f.lift(E, D, rows, sol)
            W = model.old_word({rare[K[3 * i + 1]] for i in J}, pay=False)
            pin = K[118 + 3 * c]
            assert W[abs(pin)] == int(pin > 0)
            assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in M)
            assert cut.read(M, pin) is None
            print("outside and lifted", len(M), seed, pin, 3 * k, flush=True)


if __name__ == "__main__":
    for k in (1, 2, 4):
        compare(k)
