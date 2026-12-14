"""Physical tests of the no-new-variable selector, including removed clauses."""

from collections import Counter
from itertools import product
from math import prod

import numpy as np
from inverse_rank_on_balanced_demand_words import free
from one_common_pair_of_checks_for_all_affine_marker_queries import AffinePrint, Queries
from one_pair_of_signed_demand_matrices_for_every_formula_size import Printed, Support
from one_physical_word_per_marked_demand_cover import additions, canonical, chosen_rank
from physical_fibers_above_a_signed_demand_cover import Fiber, flow_digit, paper


def lost(w, rows):
    return np.flatnonzero(~(w[abs(rows)] == (rows > 0)).any(axis=1)).tolist()


def counts(p):
    last, r = additions(p)
    assert all(np.all(abs(r[:, i]) != abs(r[:, j])) for i, j in ((0, 1), (1, 2), (0, 2)))
    assert r.max() <= last and r.min() >= -last
    P = len(p.packets)
    L = Counter(q for q, s, e in p.packets if e)
    N = len(p.pools)
    assert len(r) == 101 * P + 2 * L[3] + 4 * L[5] + 132 * N
    return N, P, L


def fibers():
    p = AffinePrint(Queries({3: ((1, 2),), 5: ((1, 4),)}, {3: (0,), 5: (0,)}, 0, 2), None)
    last, r = additions(p)
    assert counts(p) == (2, 14, {3: 6, 5: 6})
    assert len(r) == 1714 and last == 90387
    assert 101 * 14 + 3 + 2 + 120 * 2 == 1659
    defects = set()
    for d, mark in product(range(1, 15), range(2)):
        w, cls = canonical(p, mark, (d, d))
        assert (len(w) - 1, cls) == (90387, 1340052)
        f = Fiber(p, mark, (d, d))
        if d == 1:
            g = f.pools[0]
            for rev, expect in ((False, 96), (True, 3600)):
                bits = [1] * 60 + [0] * 73
                if rev:
                    bits.reverse()
                assert (
                    prod(e.count(sum(bits[:i]), False) for i, L in enumerate(g.legs) for e in L)
                    == expect
                )
                old, n, _ = f.unrank(chosen_rank(f, reverse=rev))
                assert n == 1338338 and len(lost(old, r)) == (240 if rev else 0)
        if mark:
            continue
        if 1 < d < 14:
            old, _, _ = f.unrank(chosen_rank(f, middle=True))
            assert lost(old, r) == [len(r) - 144 + d - 2]
        for g in f.pools:
            for i, legs in enumerate(g.legs):
                for e in legs:
                    q = len(e.names)
                    h = (-e.base - e.sign * min(i, g.T)) % q
                    if h >= q - 1 or (q, h) in defects:
                        continue
                    old, _, _ = f.unrank(chosen_rank(f, changed=e.names))
                    err = lost(old, r)
                    assert len(err) == 1 and r[err[0], 0] == -e.names[h if h else -1]
                    defects.add((q, h))
    assert defects == {(3, 0), (3, 1), (5, 0), (5, 1), (5, 2), (5, 3)}
    print("28 old fibers, 12 middle defects, 6 link defects, 96 vs 3600", flush=True)

    # Any of the 240 selected leaves can be omitted to get an old word.
    f = Fiber(p, 0, (7, 7))
    for group, row in product(range(2), range(120)):
        stale, _, _ = f.unrank(chosen_rank(f, miss=(group, row)))
        assert lost(stale, r) == [len(r) - 264 + 132 * group + row]
    print("single-token failures", 240, flush=True)

    # All private colors are tested locally with fixed drives from an actual word.
    w, _ = canonical(p, 0, (7, 7))
    start = p.start
    total = 0
    for q, seq, _ in p.packets:
        obj, raw, private, names = paper(q, len(seq))
        bits = tuple(int(w[abs(x)]) ^ int(x < 0) for x in seq)
        m = np.zeros(max(max(private), max(names)) + 1, dtype=np.int64)
        m[3] = 3
        m[names] = seq
        sl = slice(start, start + len(private))
        m[private] = np.arange(start, start + len(private))
        block = m[abs(raw)] * np.sign(raw)
        orig = w[sl].copy()
        for j in range(101):
            w[sl] = flow_digit(obj, q, private, names, bits, q**j)
            assert not lost(w, block)
            bad = lost(w, r)
            assert len(bad) == 1 and r[bad[0], 0] == start + free(q, len(seq))[j, 0]
            total += 1
        w[sl] = orig
        start += len(private)
    assert total == 1414
    print("single-edge defects", total, flush=True)


def header():
    host = Support.small(3)
    exemplar = None
    for mode in ("single", "balanced"):
        passed = 0
        for mask, x, i, fixed in ((251, (0, 1, 0), 0, ()), (223, (1, 0, 1), 2, (1, 0))):
            z = Printed(host, 255, i, mode=mode, fixed=fixed)
            p = Printed(host, mask, i, mode=mode, fixed=fixed)
            digits = host.unamplified(mask, x, i, x[i], fixed=fixed)
            w, n = canonical(p, x[i], digits)
            last, r = additions(p)
            assert len(w) - 1 == last == 3062660 and np.array_equal(r, additions(z)[1])
            if exemplar is None:
                exemplar = r
            assert np.array_equal(exemplar, r)
            raw = np.array(p.header)
            stale = np.array(z.header)
            assert np.count_nonzero(raw != stale) == (1 if mode == "single" else 4)
            assert len(lost(w, stale)) == 1 and not lost(w, r)
            assert n == (40615756 if mode == "single" else 40615806) + len(r)
            assert n > 0 and (not lost(w, raw))
            passed += 1
        print(mode, passed, counts(p), len(r), last, n, flush=True)


if __name__ == "__main__":
    fibers()
    header()
