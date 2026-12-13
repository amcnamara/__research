"""Three free side-three Hall blocks with independent companions.

The raw partial table survives on a fixed slice. Its six cheap edges
cannot all survive switching off. No enumeration of the full product.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

import numpy as np

from check_different_companion_deletions_on_two_rooted_hall_blocks import (
    MENU, PRICE, check_moves,
)
from check_eleven_hall_runs_on_two_free_three_by_three_blocks import F, PAIR, verified_pair
from check_hall_reports_with_a_universal_row_and_one_switch import measured_game
from check_hall_runs_on_ordered_triangular_blocks import worst_chain
from check_seventeen_runs_on_three_free_hall_blocks import inspect
from check_the_seventeenth_hall_run_on_eleven_per_shore import decode_panels, native
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_runs_on_ordered_triangular_blocks import local_starts, set_bits, submasks


AXES = range(3)
EDGES = [(v, i) for v, i in product(range(8), AXES) if not v >> i & 1]
NEED, WORDS, COST = measured_game(3, F)


def ends(e):
    v, i = e
    return {v, v ^ (1 << i)}


def incident(es):
    seen = set()
    reached = ends(es[0])
    for _ in es:
        for e in es:
            if reached & ends(e):
                seen.add(e)
                reached.update(ends(e))
    return seen


def colors(e):
    v, i = e
    return tuple(F ^ (3 if j == i else 1 << (v >> j & 1)) for j in AXES)


def common(x):
    return set.intersection(*(WORDS[z] for z in submasks(x) if COST[x] == COST[z]))


def synchronized():
    pairs = [(1 << EDGES.index((v, i))) | (1 << EDGES.index((v ^ (1 << j), i)))
             for v, i in EDGES for j in AXES if i != j and not v >> j & 1]
    assert len(pairs) == 12
    census = Counter()
    for mask in range(4096):
        if not all(mask & pair for pair in pairs):
            continue
        high = [e for k, e in enumerate(EDGES) if mask >> k & 1]
        low = [e for e in EDGES if e not in high]
        if len(incident(high)) == len(high):
            # Perpendicular high edges at both punctures forbid local reports.
            for i in AXES:
                assert {v >> i & 1 for v, d in high if d != i} == {0, 1}
            census['connected'] += 1
        else:
            assert len(low) == 6 and incident(low) == set(low)
            assert sorted(sum(v in ends(e) for e in low) for v in range(8)) == [0]*2+[2]*6
            for e, f in combinations(low, 2):
                if ends(e) & ends(f):
                    assert e[1] != f[1]
                    assert all(COST[x & y] == COST[x] == COST[y] == 4
                               for x, y in zip(colors(e), colors(f), strict=True))
            for i in AXES:
                assert {v >> i & 1 for v, d in low if d != i} == {0, 1}
                assert not set.intersection(*(common(colors(e)[i]) for e in low))
            census['six cheap edges'] += 1
    assert census == {'connected': 339, 'six cheap edges': 4}
    print('Cube high covers', census)


def host(widths):
    n = sum(widths)
    index = [(i, j) for i, w in enumerate(widths) for j in range(w)]

    def permitted(gs, i, j):
        if j >= 2*n:
            return False
        if j < n or i >= n:
            return True
        a, u = index[i]
        b, v = index[j-n]
        return a > b or (a == b and gs[a] >> (u*widths[a]+v) & 1)

    return permitted


def lift(n, start, w, label):
    earlier = ((1 << start)-1) << n
    later = (1 << n)-(1 << (start+w))
    return earlier | later | ((label % (1 << w)) << start) | ((label >> w) << (n+start))


def neighbors():
    # Two incident cubes along holes 0,1,2. Local favorite on one
    # closed star. All mixed restrictions take the independent switch.
    legal = host((3, 3, 3, 1))
    star = {(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)}
    local = lift(10, 0, 3, 54)
    switch = lift(10, 9, 1, 3)
    assert common(F-1) == {54}
    table = {}
    for a, b, c in product((1, 2, 3, 4, 6), (1, 2, 3), (1, 2, 3)):
        gs = (F-a, F-b, F-c, 1)
        assert all(COST[x] == 4 for x in gs[:3])
        box = set(product(*(set_bits(x) for x in (a, b, c))))
        level = 13 + int(box <= star or box.isdisjoint(star))
        word = local if box <= star else switch
        assert word.bit_count() == 11
        assert all(legal(gs, i, j) for i, j in combinations(set_bits(word), 2))
        table[gs] = level, word
    comparisons = voluntary = 0
    for x, y in product(table, repeat=2):
        if all(not b & ~a for a, b in zip(x, y, strict=True)):
            s, w = table[x]
            t, v = table[y]
            comparisons += 1
            assert s >= t + int(v != w)
            if v != w:
                assert all(legal(y, i, j) for i, j in combinations(set_bits(w), 2))
                voluntary += 1
    cheap = [e for e in EDGES if table[(*colors(e), 1)] == (13, switch)]
    assert len(cheap) == 6 and incident(cheap) == set(cheap)
    # Immediately after switch-off all six must be at their floors.
    # No *actual* eleven-vertex report persists on all their floor descendants.
    candidates = set()
    for i in AXES:
        for w in common(colors(cheap[0])[i]):
            if all(w in common(colors(e)[i]) for e in cheap):
                candidates.add((i, w))
    assert not candidates and voluntary
    print('Two cubes, points, comparisons, voluntary changes, raw names',
          len(table), comparisons, voluntary, hex(local), hex(switch))


def emit(m, t, names, ranks):
    # Three free blocks. The 11-run pair is a single six-row panel.
    widths = [6, 3] + [2]*m + [1]*t
    one = [(w & 7) | (((w >> 6) & 7) << 3) for w in names[:512]]
    square = {k: min(ws, default=0) for k, ws in MENU.items()}
    square[15] = 14
    choices = [names, one] + [square]*m + [{0: 0, 1: 3}]*t
    heights = [ranks, ranks] + [PRICE]*m
    masks = [PAIR, F] + [15]*m + [1]*t
    c = GateList(27+4*m+t)
    counts, panels = [], []
    at = 0
    for i, (w, mask) in enumerate(zip(widths, masks, strict=True)):
        after = at+mask.bit_count()
        if w == 1:
            counts.append(at)
            panels.append((1, [{3: at}]))
        else:
            inc, starts = local_starts(c, list(range(at, after)), mask, choices[i], heights[i])
            counts.extend(inc)
            panels.append((w, starts))
        at = after
    assert at == c.inputs and len(counts) == 17+3*m+t
    return decode_panels(c, panels, counts), choices, masks


def test(m, t, names, ranks):
    program, choices, full = emit(m, t, names, ranks)
    c, _, _, plain = program
    widths = [6, 3] + [2]*m + [1]*t
    n = sum(widths)
    legal = host([3, 3, 3] + widths[2:])
    assert c.ops.count(2) == len(c.inversions) == (16+3*m+t).bit_length()

    def raw(gs):
        return (gs[0] & F, gs[0] >> 9, *gs[1:])

    def reference(gs):
        for i, g in enumerate(gs):
            w = choices[i][g]
            if w:
                return lift(n, sum(widths[:i]), widths[i], w)
        return 0

    route = [tuple(full)]
    for i, g in enumerate(full):
        path = (list(worst_chain(g, choices[i], ranks)) if i < 2 else
                [15, 7, 3, 1, 0] if g == 15 else [1, 0])
        route.extend((0,)*i + (u, *full[i+1:]) for u in path[1:])
    assert len(route) == 1+c.inputs
    rng = Random(20261213)
    cases = list(route)
    cases.extend(tuple(rng.getrandbits(k.bit_count()) for k in full) for _ in range(512))
    cases.extend((0,)*(2+m)+tuple(x >> j & 1 for j in range(t)) for x in range(1 << t))
    for i in range(m):
        cases.extend((0,)*(2+i) + (z,) + (0,)*(m+t-i-1) for z in range(16))
    order = [(i, j) for i, mask in enumerate(full) for j in set_bits(mask)]
    answers = [reference(x) for x in cases]
    for p in range(0, len(cases), 4096):
        batch = cases[p:p+4096]
        inputs = [sum((x[i] >> j & 1) << k for k, x in enumerate(batch)) for i, j in order]
        inspect(np.array(answers[p:p+4096], dtype=np.uint64), inputs, program)
        if p == 0:
            values = c.evaluate(inputs, (1 << len(batch))-1)
            sig = [sum((values[z] >> j & 1) << i for i, z in enumerate(c.inversions))
                   for j in range(len(route))]
    starts = [i for i in range(len(route)) if answers[i] and (not i or answers[i-1] != answers[i])]
    assert len(starts) == len({sig[j] for j in starts}) == 17+3*m+t
    for i, gs in enumerate(cases[:len(route)+512]):
        w = answers[i]
        if w:
            assert w.bit_count() == n+1
            assert all(legal(raw(gs), x, y) for x, y in combinations(set_bits(w), 2))
    print('m,t,side,inputs,plain,with signed outputs,NOTs,cases,runs',
          m, t, n, c.inputs, plain, len(c.ops), len(c.inversions), len(cases), len(starts))
    end = starts[-1]
    if t and len(starts) == 33:
        native([(raw(route[j]), answers[j]) for j in (end-1, end)], side=n, permission=legal)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    synchronized()
    neighbors()
    check_moves()
    names, ranks = verified_pair()
    for m, t in ((0, 1), (5, 0), (5, 1), (0, 15), (0, 16)):
        test(m, t, names, ranks)
