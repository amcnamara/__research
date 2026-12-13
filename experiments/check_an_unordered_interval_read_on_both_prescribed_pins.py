"""Build a new check basis, permute both shores and compare interpolation ranks."""
from functools import reduce
from math import comb
from operator import xor

import numpy as np

from check_two_shore_relabellings_of_a_protected_regular_bit import (
    MiniDecoder, cube, read as ordered, read_bit, rows_of, scramble, small_layout, syndrome,
)
from interpolating_binary_tensor_rows_from_unordered_intervals import (
    coeff, intervals, prefix_mask, read, runs,
)
from interpolating_a_prescribed_tensor_at_the_forced_ranks import partial_orders
from orienting_overlapping_ternary_paths_in_a_permuted_regular_prism import path
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular, TernaryLift
from witness_pencils import rank


def supports():
    anchors = [16, 17, 20, 23, 42, 62, 63]
    gaps = [range(i+1, j) for i, j in zip(anchors, anchors[1:]) if i+1 < j]
    return [sorted(anchors+[x for g in gaps for x in g[b::2]]) for b in (0, 1)]


def changed():
    model, ker = small_layout()
    active = [j for j in range(64) if ker >> j & 1]
    dense = [sum(1 << i for i in pp) for pp in supports()]
    assert rank(dense) == 2 and all((h & ker).bit_count() % 2 == 0 for h in dense)
    # Fill to a basis without introducing any new long paths.
    simple = [1 << i for i in range(64) if i not in active]
    simple += [(1 << a) | (1 << b) | 1 for a, b in zip(active, active[1:])]
    for h in simple:
        if rank(dense+[h]) > len(dense):
            dense.append(h)
    assert len(dense) == rank(dense) == 63
    assert all((h & ker).bit_count() % 2 == 0 for h in dense)
    return ExactRegular(TernaryLift(64, dense, model.c.offset, 0), model.triples), ker


def price():
    def block(i, j):
        return reduce(xor, (coeff(x//16, x//4 % 4, x % 4) for x in range(i, j)), 0)

    assert rank([block(i, i+2) for i in range(16, 64, 2)]) == 3
    paths = [path(p) for p in supports()]
    names, before, after = next(partial_orders(paths, set(range(64))))
    groups = list(intervals(names, before, after, set(range(16, 64))))
    assert [len(g) for g in groups] == [2, 2, 1, 2, 1, 18, 1, 19, 2]
    obs = [block(min(g), max(g)+1) for g in groups]
    assert rank([block(g[0], g[0]+1) for g in groups if len(g) == 1]) == 2
    assert rank(obs) == 4 and all(rank(obs[:i]+obs[i+1:]) == 4 for i in range(len(obs)))
    print("extensions in one orientation, coefficient masks", 16*comb(18, 9)*comb(19, 9), obs)


def printed():
    m, kernel = changed()
    print("N, k, budget, rep", m.size, m.k, m.t, m.c.rep, flush=True)
    assert 18*m.k > 2*m.t and m.k % 2 == 0
    rows = rows_of(m)
    delta = np.frombuffer(m.lift(kernel), dtype=np.uint8)
    assert delta[m.marker] and not any(syndrome(rows, delta))
    for flip in range(2):
        w = np.frombuffer(m.lift(cube(2, 3)), dtype=np.uint8)
        w[m.marker] ^= flip
        if flip:
            pos = m.fixed+3*m.k*(21-16)
            assert w[pos]
            w[pos:pos+3*(m.k//2):3] ^= 1
        expected = int(w[m.marker])
        assert expected == 1-flip and int(w.sum()) <= m.t < int((w ^ delta).sum())
        true = syndrome(rows, w)
        shuffled, p, ri, ci = scramble(rows, m.marker, 83501+flip)
        word = np.empty_like(w)
        word[ci] = w
        rhs = syndrome(shuffled, word)
        assert np.array_equal(np.frombuffer(rhs, dtype=np.uint8), np.frombuffer(true, dtype=np.uint8)[ri])
        assert ordered(shuffled, rhs, p, {}) is None
        stats = {}
        value = read(shuffled, rhs, p, stats)
        print("weight, expected, answer, comparisons", int(w.sum()), expected, value, stats, flush=True)
        assert value == expected and stats["ties"] == flip
        assert stats["paths"] == [27, 27, 28, 28]
        for comp in ("all singletons", "active singletons"):
            old, trials = stats[comp]
            assert old is None and max(x[1] for x in trials) < 4
        assert any(r == 4 and ok and loss == flip*m.k//2 for _, r, ok, loss in stats["trials"])
        previous = ordered(rows, true, m.marker, {})
        nonlinear = read_bit(m, true, MiniDecoder(2), {})
        assert previous == (None if flip else expected) and nonlinear == expected
        print("restored", previous, nonlinear, flush=True)
        del shuffled, ri, ci


if __name__ == "__main__":
    price()
    printed()
