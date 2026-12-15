"""Test actual three-colour short links on the single strip, including failed trials."""

from itertools import product

from checking_a_cycle_of_locally_complete_ternary_strips import fixture, literal
from checking_matching_requests_without_the_construction_labels import shuffle
from programming_a_single_ternary_strip_by_matching_requests import (
    TEST,
    design,
    map_rows,
    pad,
    prescribe,
    step,
)
from recovering_the_clause_matrix_of_a_single_ternary_strip import probe, recover


def table():
    counts = []
    for u, v in product(range(2), repeat=2):
        rows = map_rows(TEST, -1)
        start = 2 - u, 1 + u
        p = [0, 2, 1] + [0] * 5 + [1 + v, (2 + v) % 3] + [0] * 8
        q = [0] * 7 + [v + 1, v + 1] + [0] * 9
        a = [(start, None)]
        for i, r in enumerate(rows):
            a = [
                (y, (1 - b) % 3 if i == 8 else z)
                for x, z in a
                for y, b in step(*r, p[i], q[i])[x]
            ]
        end = [z for y, z in a if y == start]
        assert set(end) == {u + v}
        counts.append(len(end))
    print("multiplicities", counts, flush=True)


def marked(B, signs, rows, indices, seed):
    shape = design(B, signs)
    k, U, _, Q, d, gates = shape
    H = prescribe(gates, Q, signs, rows)
    C, K = fixture(len(U), k, d, Q[0], Q[2], seed)
    J = [literal(K, e, t) for e, t in H.items()]
    exposed = [probe(shape, i, v) for i, v in indices]
    assert len(set(exposed) - set(H)) == len(indices)
    return C, J, [[literal(K, e, (1 - t) % 3) for t in range(3)] for e in exposed]


def small(seed):
    # Only the first row is used to observe the two disabled bits.
    signs, rows = [1, -1, 1], [{0, 3}, {0, 3}, {1, 2}]
    C, J, (X, T) = marked(4, signs, rows, [(0, 1), (0, 2)], seed)
    images = {(u + v, u + w) for u, v, w in product(range(2), repeat=3) if v or w}
    assert all(
        {(a * x + b * t) % 3 for x, t in images} == {0, 1, 2}
        for a, b in ((0, 1), (1, 0), (1, 1), (1, 2))
    )
    assert {t for x, t in images if x == 0} == {1}
    D, tr = shuffle(pad(C, J + [X[0]]), seed)
    R = recover(D)
    assert R.program.observed == [(0, 1, 0)]
    W = R.binary()
    assert [j for j, e in enumerate(map(tr, T)) if W[abs(e)] == (e > 0)] == [1]
    print("prefix", seed, len(C), len(J), len(D), X, T, sorted(images), flush=True)
    del R, W
    for x, t in product(range(3), repeat=2):
        D, tr = shuffle(pad(C, J + [X[x], T[t]]), seed + 3 * x + t)
        R = recover(D)
        assert R and R.program.rows == rows
        assert sorted(R.program.observed) == [(0, 1, x), (0, 2, t)]
        W = R.binary()
        if (x, t) in images:
            assert W and all(W[abs(e)] == (e > 0) for e in (tr(X[x]), tr(T[t])))
        else:
            assert W is False
        del R, W
    print("trials", seed, len(D), len(images), 9 - len(images), flush=True)


if __name__ == "__main__":
    table()
    for seed in (37, 38):
        small(seed)
