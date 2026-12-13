"""Joint tests at 485, 500 and their first price-two intersection.

Reported heights are comparisons, not certificates on the full lattice.
Use 30-bit incidence words throughout and count every changed answer.
"""

from collections import Counter
from functools import cache
from itertools import product

import numpy as np

from check_eleven_hall_runs_on_two_free_three_by_three_blocks import verified_pair
from check_majority_at_the_last_square_of_five_hall_blocks import (
    CLOSED, COST, FAVORITE, FULL, PAIRS, WORDS, common, last, le, lift, vote,
)
from check_returning_to_the_first_live_block_of_five_hall_squares import legal

SINGLE = tuple(sorted({g for pair in PAIRS for g in pair}))
COLORS = ((510, 495), (509, 503))
ROOT = (485, 500)
MEET = 484
BITS = (0, 1)
VOTERS = range(3)
AXES = range(4)
TAILS = tuple(product(SINGLE, repeat=4))
ALL = np.array(list(product(CLOSED, repeat=4)))
FALL = lift(15, 0, 3, 39)
FIRST = {w: lift(15, 0, 3, w) for g in ROOT for w in WORDS[g]}
BASE = {FIRST[w] for w in WORDS[MEET]}
PHYSICAL = {i: {g: lift(15, 3+3*i, 3, FAVORITE[(FULL ^ g).bit_length()-1])
                for g in SINGLE} for i in VOTERS}


def majority(y):
    return int(sum(map(vote, y[:3])) >= 2)


def patterns(b):
    # One common word throughout, or two words selected by the
    # physical majority hole in exactly one voting position.
    first = tuple(sorted(FIRST[w] for w in WORDS[ROOT[b]]))
    yield from ((None, w, w) for w in first)
    for i in VOTERS:
        cols = [first+(PHYSICAL[i][g],) for g in COLORS[b]]
        yield from ((i, u, v) for u, v in product(*cols) if u != v)


def survives(pattern):
    return all(w not in FIRST.values() or w in BASE for w in pattern[1:])


def admitted(rows):
    good = tuple(map(survives, rows))
    return all(good) or any(good[b] and rows[b][0] is None for b in BITS)


def corners(b, row):
    i, u, v = row
    for y in TAILS:
        if majority(y) != b:
            continue
        if i is None:
            yield y, u
        else:
            # In the minority row the nonvoter breaks ties.
            k = COLORS[b].index(y[i]) if vote(y[i]) == b else vote(y[3])
            yield y, (u, v)[k]


def boxes():
    for g in SINGLE:
        assert common(g) == {FAVORITE[(FULL ^ g).bit_length()-1]}
    assert COST[MEET] == 2 and WORDS[MEET] == {39, 60}
    assert all(COST[g] == 3 and len(WORDS[g]) == 3 for g in ROOT)
    assert all(len([h for h in CLOSED if le(g,h) and h in SINGLE]) in (1, 2)
               for g in CLOSED)
    for b in BITS:
        panels = {x: {y for y in product(*x) if majority(y) == b}
                  for x in product(PAIRS, repeat=4)}
        histogram = Counter()
        for x, panel in panels.items():
            assert len(panel) == 8
            for i, s in product(AXES, BITS):
                t = list(x[i])
                t[s] = next(h for h in COLORS[s] if h != t[s])
                other = x[:i]+(tuple(t),)+x[i+1:]
                meet = panel & panels[other]
                histogram[len(meet)] += 1
                if len(meet) == 2:
                    assert i < 3 and s == b and all(vote(y[i]) != b for y in meet)
                    assert {vote(y[3]) for y in meet} == set(BITS)
        assert histogram == {2: 768, 4: 512, 6: 768}
        for row in patterns(b):
            i, u, v = row
            table = dict(corners(b, row))
            for x, panel in panels.items():
                mode = u if i is None else (u, v)[COLORS[b].index(x[i][b])]
                assert sum(table[y] == mode for y in panel) == (8 if i is None else 7)
        print("Branch, overlaps, common maps", ROOT[b], histogram,
              Counter((r[0] is None, survives(r)) for r in patterns(b)))


@cache
def allowed(g, word):
    # At most one block supplies the word. Check the actual cross cells
    # on the reference input, then on every one-axis substitution.
    sample = (g,)+(FULL,)*4
    if not legal(sample, word):
        return np.zeros(len(ALL), dtype=bool)
    ok = np.ones(len(ALL), dtype=bool)
    for i in AXES:
        for h in CLOSED:
            q = sample[:i+1]+(h,)+sample[i+2:]
            if not legal(q, word):
                ok &= ALL[:,i] != h
    return ok


@cache
def locations(y):
    return np.flatnonzero(np.all((ALL & y) == ALL, axis=1))


@cache
def layer(b, row):
    """All price-four tail restrictions of the adverse profiles."""
    chosen = np.zeros(len(ALL), dtype=np.int64)
    broken = np.zeros(len(ALL), dtype=bool)
    for y, w in corners(b, row):
        loc = locations(y)
        prev = chosen[loc]
        broken[loc] |= ((prev != 0) & (prev != w)) | ~allowed(ROOT[b], w)[loc]
        chosen[loc] = w
    level = np.where(broken, 19, np.where(chosen, 20, 21)).astype(np.int8)
    return level, np.where(level == 20, chosen, FALL)


def shared(rows):
    # The level can stay 20 if each tight parent gives the same
    # surviving report. Otherwise use 39 in the first block.
    (l, u), (r, v) = (layer(b, rows[b]) for b in BITS)
    w = np.where(l == 20, u, v)
    ok = (l >= 20) & (r >= 20) & ((l == 21) | (r == 21) | (u == v))
    ok &= (w != FIRST[45]) & (w != FIRST[54])
    assert not np.any((l == 21) & (r == 21))
    return np.where(ok, 20, 19).astype(np.int8), np.where(ok, w, FALL)


@cache
def triples():
    indices = {tuple(map(int, y)): n for n, y in enumerate(ALL)}
    tests = []
    for fixed, h, pairs in product(AXES, CLOSED, product(PAIRS, repeat=3)):
        box = pairs[:fixed]+((h,),)+pairs[fixed:]
        tests.append([indices[y] for y in product(*box)])
    return np.array(tests)


def compare(arr, lower):
    h, w = arr
    l, v = lower
    assert np.all(l + (v != w) <= h)


@cache
def moves():
    edges = []
    index = np.arange(len(ALL)).reshape((len(CLOSED),)*4)
    for axis in AXES:
        view = np.moveaxis(index, axis, 0)
        for g, h in product(CLOSED, repeat=2):
            if h != g and le(h,g):
                edges.append((view[CLOSED.index(g)].ravel(), view[CLOSED.index(h)].ravel()))
    return np.hstack([p for p, _ in edges]), np.hstack([q for _, q in edges])


def check(g, arr):
    h, w = arr
    assert all(np.all((w != z) | allowed(g, int(z))) for z in np.unique(w))
    p, q = moves()
    compare((h[p], w[p]), (h[q], w[q]))
    assert h.min() >= COST[g]+16 and h.max() == COST[g]+18
    counts = (h[triples()] == h.max()).sum(axis=1)
    assert counts.min() >= 2
    return Counter(counts.tolist())


def comparison():
    for b in BITS:
        for row in patterns(b):
            h, w = layer(b, row)
            check(ROOT[b], (h, w))
            # At the floor, two opposite singles cannot occur with
            # all other coordinates identical.
            lows = (h == 19).reshape((len(CLOSED),)*4)
            for axis, (x, y) in product(AXES, PAIRS):
                view = np.moveaxis(lows, axis, 0)
                assert not np.any(view[CLOSED.index(x)] & view[CLOSED.index(y)])
    # All earlier upper replies have height at least 21. On a
    # possible tie check the strict inequality for this branch.
    for b in BITS:
        for h in CLOSED:
            if le(ROOT[b], h):
                for v in product((-1, 0, 1), repeat=3):
                    if v.count(1-b) >= 2:
                        assert last(h, *v)[0] == 22
    histogram, counts = Counter(), Counter()
    for rows in product(patterns(0), patterns(1)):
        counts[admitted(rows)] += 1
        if not admitted(rows):
            continue
        shared_table = shared(rows)
        histogram.update(check(MEET, shared_table))
        for b in BITS:
            compare(layer(b, rows[b]), shared_table)
    assert counts == {True: 605, False: 1159}
    print("Admitted, tests per mask and high multiplicities", counts,
          len(triples()), histogram, "cover edges", len(moves()[0]))


def replay_pair():
    """Test both orientations of the old eleven-run witness on the singles."""
    names, ranks = verified_pair()
    for b, i in product(BITS, VOTERS):
        rule = (i,)+tuple(PHYSICAL[i][g] for g in COLORS[b])
        for y, w in corners(b, rule):
            g = y[i]
            if b:
                g = ((g & 73) << 1) | ((g & 146) >> 1) | (g & 292)
            index = g + (y[3] << 9)
            t = names[index]
            local = (t & 7) | (((t >> 6) & 7) << 3)
            if b:
                local = (local & 39) | ((local & 8) << 1) | ((local & 16) >> 1)
            assert ranks[index] == 9 and w == lift(15, 3+3*i, 3, local)


def dead_slot(b, row):
    """Realize the illegal answer by one majority choice per voter."""
    i, u, v = row
    holes = [COLORS[b][0]]*3
    dead = FIRST[(45, 54)[b]]
    if u != dead:
        assert v == dead
        holes[i] = COLORS[b][1]
    return holes


def excluded():
    """Only use the single-exception rule and the two-highs test.

    Repeated exceptional profiles on the losing side have the very
    same name. On the surviving side we allow either phase at every
    shifted projection.
    """
    cases = Counter()
    for rows in product(patterns(0), patterns(1)):
        if admitted(rows):
            continue
        bad = [b for b in BITS if not survives(rows[b])]
        assert bad
        if len(bad) == 2:
            axes = list(zip(*(dead_slot(b, rows[b]) for b in BITS)))
            assert all(x in PAIRS for x in axes)
            # At most two exceptional profiles, against two
            # disjoint triples needing two high points apiece.
            profiles = list(product(*axes, PAIRS[0]))
            sets = [[y for y in profiles if majority(y) == b] for b in BITS]
            assert list(map(len, sets)) == [8, 8]
            for high in product(*sets):
                assert min(sum(y[-1] == h for y in high) for h in PAIRS[0]) < 2
            cases["both"] += 1
            continue
        b, = bad
        i, u, v = rows[1-b]
        assert i is not None and u != v
        bad_holes = dead_slot(b, rows[b])
        seats = [j for j in VOTERS if j != i]
        shared_bad = []
        for t in BITS:
            fixed = COLORS[1-b][t] & bad_holes[i]
            assert fixed in CLOSED and COST[fixed] == 4
            triples_here = tuple((bad_holes[j], COLORS[1-b][0])
                                 for j in seats)+(PAIRS[0],)
            profiles = list(product(*triples_here))
            assert len(profiles) == 8
            assert all(p in PAIRS or p[::-1] in PAIRS for p in triples_here)
            # Both other voters on b: both parents at i have a
            # forbidden modal answer save one exception, so no high.
            # Both on 1-b: at most one high for either phase.
            for phase in ((u, v), (v, u)):
                assert sum(x == (u, v)[t] for x in phase) == 1
            # Every other high charges its bad parent. These are
            # the same four positions for either value of t.
            mixed = set()
            for a, c, d in profiles:
                if vote(a) == vote(c):
                    continue
                h = bad_holes.copy()
                h[seats[0]], h[seats[1]] = a, c
                y = tuple(h)+(d,)
                assert majority(y) == b
                z = y[:i]+(COLORS[1-b][t],)+y[i+1:]
                assert majority(z) == 1-b
                mixed.add(y)
            shared_bad.append(mixed)
        assert shared_bad[0] == shared_bad[1] and len(shared_bad[0]) == 4
        # Each triple needs one or more mixed highs. Even granting
        # a free exceptional position, one name cannot satisfy both.
        for w, p, q in product((0, u, v), ((u, v), (v, u)), ((u, v), (v, u))):
            # Grant all high levels allowed by the two common runs.
            counts = [sum(z == required for z in phase) + (w == required)
                      for required, phase in ((u, p), (v, q))]
            assert min(counts) < 2
        cases["one"] += 1
    assert cases == {"both": 361, "one": 798}
    print("Forced exclusions", cases)


if __name__ == "__main__":
    boxes()
    replay_pair()
    excluded()
    comparison()
