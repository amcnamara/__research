"""Price the six pairs from the real signed chart without a producer order."""

from itertools import combinations
from random import Random

import finding_a_cover_by_one_ternary_equation_per_square as f
import numpy as np
from reading_three_unavoidable_reversals_on_a_ternary_chart import positive
from two_option_names_on_a_single_three_reversal_request import (
    graph,
    prepare,
    printed_rows,
    reduce_affine,
    sloped,
    three,
    transformed,
)


def rare(B, t):
    r, m = B.M.local[t]
    x = B.M.source.cores[t].sites[r.bit_length() - 1]
    return -x if m & r else x


def switches(C, literal):
    """Return each minimum triple, its distinct bit argument, and the two
    original rare names if it contains the requested link."""
    B = prepare(C, literal)
    assert rare(B, B.req) == literal
    R = B.ports + [-1]
    F = reduce_affine(
        np.array([[f.value(row, f.L(i + 1)) for i in R] for row in B.U + [B.fix]])
    )
    assert np.array_equal(B.V @ F % 3, B.H)
    X = dict(zip(R, F))
    rows = []
    for _, center, (_, sc, N, e, v, _, _) in positive(B.E, B.D, B.req):
        val = {i: f.value(f.L(i + 1), center) for i in N}
        x = {i: sc[i] * (X[i] - val[i] * X[-1]) % 3 for i in N}
        assert not (sum(x.values()) % 3).any()
        z = (x[N[0]] - x[N[1]]) % 3
        opt = []
        if e in N:
            assert np.array_equal(x[e], v * X[-1] % 3)
            for i in N:
                if i == e:
                    continue
                assert any(not ((z - s * (x[i] - x[e])) % 3).any() for s in (1, -1))
                raw = (val[i] + sc[i] * v) % 3
                (t,) = [t for (c, _), t in B.E[i][2].items() if c == raw]
                opt.append(rare(B, t))
        rows.append((N, z, opt))
    return B.H, rows


def run(n, seed):
    C, K = transformed(printed_rows(6 * n, three(graph(n, 2), (0, 1, 2))), Random(seed))
    H, rows = switches(C, K[4])
    assert len(rows) == 4
    by_index = [j for j, (_, _, o) in enumerate(rows) if o]
    assert len(by_index) == 2
    for _, z, _ in rows:
        assert not sloped(H, [z], [])[2]
    wins = [
        (i, j)
        for i, j in combinations(range(4), 2)
        if sloped(H, [rows[i][1], rows[j][1]], [])[2]
    ]
    assert len(wins) == 6 if n == 7 else wins == [tuple(by_index)]
    print(len(C), seed, K[4], wins, [rows[i][2] for i in by_index], flush=True)


if __name__ == "__main__":
    assert __debug__
    for n in (7, 10, 13):
        for seed in (37, 38):
            run(n, seed)
