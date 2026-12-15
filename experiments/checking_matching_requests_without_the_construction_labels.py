"""Unmarked CNF tests for the matching program and the binary subcase."""

from itertools import product
from random import Random

from programming_a_single_ternary_strip_by_matching_requests import (
    encode,
    evaluate,
    pad,
)
from reading_a_ternary_strip_through_horizontal_bridges import read as previous
from recovering_the_clause_matrix_of_a_single_ternary_strip import recover


def shuffle(D, seed):
    r = Random(seed + 1854)
    v = sorted({abs(x) for row in D for x in row})
    h = r.sample(v, len(v))
    w = {i: j * r.choice((-1, 1)) for i, j in zip(v, h, strict=True)}

    def tr(x):
        return w[x] if x > 0 else -w[-x]

    result = [tuple(tr(t) for t in r.sample(row, 3)) for row in D]
    r.shuffle(result)
    return result, tr


def check(seed):
    # With no unary row, the third, fourth and fifth clauses enforce
    # at most one. Two positive pairs with one common endpoint force it.
    signs = [1, 1, -1, -1, -1]
    A, B, C = {0, 1}, {0, 2}, {1, 2}
    core = first = original = None
    for i in (1, 0):
        rows = [A if i else C, B, A, B, C]
        F, J, rails = encode(3, signs, rows, seed)
        if core:
            assert F == core and rails == original
            assert sum(x != y for x, y in zip(J, first, strict=True)) == 4
        else:
            core, first, original = F, J, rails
        log = []
        assert previous(F, J, log, cap=5) is None
        D, tr = shuffle(pad(F, J), seed)
        R = recover(D)
        P = R.program
        assert (P.signs, P.rows, P.fixed) == (signs, rows, {})
        assert R.solve(cap=2) is None
        W = R.binary()
        a, b = map(tr, rails[0])
        for bit, v in enumerate((a, b)):
            assert (W[abs(v)] == (v > 0)) == (bit == i)
        for bits in product(range(2), repeat=3):
            assert bool(R.lift(bits)) == evaluate(bits, signs, rows)
        print(
            "forced", seed, i, len(F), len(J), len(D), rails[0], (a, b), log, flush=True
        )
        del R, P, W, D
        # Encode the wrong trial itself as four more clauses, with new
        # helper names, and submit only the shuffled complete print.
        D, _ = shuffle(pad(F, J + [rails[0][1 - i]]), seed + 1)
        R = recover(D)
        assert R.program.fixed == {0: 1 - i} and R.binary() is False
        del R, D

    for j, row in enumerate([set(), {0}, {0, 1, 2}]):
        F, J, rails = encode(3, [1], [row], seed)
        R = recover(shuffle(pad(F, J), seed)[0])
        assert R.program.rows == [row] and bool(R.solve()) == (j > 0)
        assert [R.binary() is False, bool(R.binary()), R.binary() is None][j]
    F, J, _ = encode(1, [1], [{0}], seed)
    D = pad(F, J)
    for broken in (D[:-1], D[:-1] + (D[-2],), D + (D[-2],), D + ((0, 1, 2),)):
        assert recover(broken) is None
    print("empty, unit, refusal, four malformed", seed, flush=True)


if __name__ == "__main__":
    for seed in (37, 38):
        check(seed)
