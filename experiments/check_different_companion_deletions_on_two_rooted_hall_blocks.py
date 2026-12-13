"""Reach two conflicting predecessors, descend through both, and emit the side-ten Hall selector."""

from itertools import combinations, product
from random import Random

from check_hall_reports_with_a_universal_row_and_one_switch import bits, measured_game
from check_hall_runs_on_ordered_triangular_blocks import worst_chain
from check_the_hidden_meets_in_a_terminal_hall_switch import (
    CORNERS, GRID, INNER, check_slice, compare, down, le,
)
from check_the_seventeenth_hall_run_on_eleven_per_shore import (
    ROOT, decode_panels, labels, native,
)
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_runs_on_ordered_triangular_blocks import local_starts, set_bits, submasks


NEED, MENU, PRICE = measured_game(2, 15)
ALLOWED = (ROOT, ROOT, 15)


def losses(x, w):
    return {a for a in submasks(x) if w not in MENU[a] and PRICE[a]+1 == PRICE[x]}


def check_moves():
    assert set(NEED.values()) == {3, 5, 10, 12, 15}
    cases = extensions = 0
    for x, words in MENU.items():
        for w in words:
            cases += 1
            prior = [y for y in MENU if not x & ~y and PRICE[y] <= PRICE[x]+1]
            extensions += len(prior)
            a = min(losses(x, w))
            for y in prior:
                assert any(not a & ~b for b in losses(y, w))
    assert losses(7, 13) == {5} and losses(11, 13) == {10}
    assert losses(3, 13) == {0, 1, 2}
    assert not any(all(PRICE[y ^ bit]+1 == PRICE[y] for y in (7, 11))
                   for bit in bits(NEED[13]))
    print("All reports with surplus, comparable earlier settings", cases, extensions)


def permits(gs, i, j):
    if j >= 20:  # two isolated vertices
        return False
    if j < 10 or i >= 10:
        return True
    a, u = divmod(i, 4)
    b, v = divmod(j-10, 4)
    return a > b or (a == b and (gs[a] >> ((4 if a < 2 else 2)*u+v)) & 1)


def lift(block, w):
    start = 4*block
    side = 4 if block < 2 else 2
    early = ((1 << start)-1) << 10
    late = (1 << 10)-(1 << (start+side))
    return early | late | ((w % (1 << side)) << start) | ((w >> side) << (10+start))


def valid(gs, word):
    return word.bit_count() == 11 and all(permits(gs, i, j)
                                           for i, j in combinations(set_bits(word), 2))


def adjacent(c):
    return [g for g in INNER if le(g, c) and any(x == y for x, y in zip(c, g))]


def preceding_slices():
    # Consistent partial table only. Direct at the common initial slice.
    e, f = CORNERS[0], CORNERS[-1]
    r, s = down(adjacent(e)), down(adjacent(f))
    assert len(r) == len(s) == 5
    # 55 denotes a word of the first root. 256+w denotes companion word w.
    tables = {
        15: {g: (12, 55) if g == e else (11, 263) if g in r else (12, 270) for g in GRID},
        7: {g: (12, 55) if g == e else (10, 269) if g in s else
            (11, 269) if g == f else (11, 263) for g in GRID},
        11: {g: (10 if g in r else 11, 269) for g in GRID},
        3: {g: (11 if g in (e, f) else 10, 269) for g in GRID},
    }
    checks = 0
    for x, row in tables.items():
        check_slice({g: (k, w if w < 256 else 0) for g, (k, w) in row.items()}, PRICE[x])
        for g, (_, w) in row.items():
            if w >= 256:
                assert w-256 in MENU[x]
            assert valid((*g, x), lift(0, w) if w < 256 else lift(2, w-256))
        for y, col in tables.items():
            if not y & ~x:
                compare(row, col)
                checks += sum(le(b, a) for a, b in product(row, col))
    # Run one admissible path 15 -> 7 -> 3.  At corner e, too large at
    # 7, we also have to restrict its earlier certificate at 15 to 11.
    for x, w, y in ((15, 14, 7), (7, 7, 3), (15, 14, 11), (3, 13, 0)):
        assert y in losses(x, w)
        assert {tables[x][m][1] for m in INNER if tables[x][m][0] > 8+PRICE[x]} == {256+w}
    assert all(tables[15][m] == (11, 263) for m in adjacent(e))
    assert 11 in losses(15, 7)
    for x, y in ((15, 7), (15, 11)):
        assert all(tables[y][g][0] <= 9+PRICE[y] or
                   all(tables[x][m][0] == 8+PRICE[x] for m in adjacent(g)) for g in CORNERS)
    for g, prior in ((e, 11), (f, 7)):
        assert tables[3][g][0] > 9+PRICE[3]
        assert [x for x in (7, 11) if all(tables[x][m] == (10, 269)
                                           for m in adjacent(g))] == [prior]
    assert all(tables[3][m] == (10, 269) for m in INNER)
    assert valid((*e, 3), lift(0, 55)) and tables[7][e][1] != tables[3][e][1]
    print("Partial masks, comparisons, voluntary replacement", 4*len(GRID), checks,
          hex(lift(0, 55)), hex(lift(2, 13)))


def emit():
    first, rank = labels()
    last = {g: min(words, default=0) for g, words in MENU.items()}
    last[15] = 14
    c = GateList(sum(g.bit_count() for g in ALLOWED))
    panels, counts = [], []
    at = 0
    for i, g in enumerate(ALLOWED):
        raw = [c.zero]*16
        for e in set_bits(g):
            raw[e] = at
            at += 1
        thresholds, starts = local_starts(c, raw, g, first if i < 2 else last,
                                          rank if i < 2 else PRICE)
        counts.extend(thresholds)
        panels.append((4 if i < 2 else 2, starts))
    assert at == c.inputs == 32 and len(counts) == 17
    circuit, word, opposite, plain = decode_panels(c, panels, counts)
    assert len(circuit.inversions) == circuit.ops.count(2) == 5
    print("Entries before/after opposite rails, NOTs", plain, len(c.ops), len(c.inversions))
    return circuit, word, opposite, first, rank, last


def trace():
    circuit, word, opposite, first, rank, last = emit()
    chain = [ALLOWED]
    for i in range(2):
        for g in list(worst_chain(ROOT, first, rank))[1:]:
            chain.append((*chain[-1][:i], g, *chain[-1][i+1:]))
    chain.extend((0, 0, x) for x in (7, 3, 1, 0))
    assert len(chain) == 33
    samples = list(chain)
    for g in submasks(ROOT):
        samples.extend(((g, 0, 0), (0, g, 0)))
    samples.extend((0, 0, x) for x in MENU)
    rng = Random(130613)
    samples.extend(tuple(g & rng.getrandbits(16) for g in ALLOWED) for _ in range(512))
    order = [(i, e) for i, g in enumerate(ALLOWED) for e in set_bits(g)]
    answers = []
    for at in range(0, len(samples), 1024):
        batch = samples[at:at+1024]
        inputs = [sum(((gs[i] >> e) & 1) << j for j, gs in enumerate(batch)) for i, e in order]
        values = circuit.evaluate(inputs, (1 << len(batch))-1)

        def read(wires, j):
            return sum(((values[p] >> j) & 1) << i for i, p in enumerate(wires))

        for j, gs in enumerate(batch):
            choices = first[gs[0]], first[gs[1]], last[gs[2]]
            chosen = next((lift(i, w) for i, w in enumerate(choices) if w), 0)
            assert read(word, j) == chosen
            assert read(opposite, j) == ((1 << 20)-1-chosen if chosen else 0)
            assert not chosen or valid(gs, chosen)
            answers.append(chosen)
    starts = [i for i in range(len(chain)) if answers[i] and (not i or answers[i] != answers[i-1])]
    assert len(starts) == 17 and [chain[i][2] for i in starts[-3:]] == [15, 7, 3]
    print("Cases, chain points, positive runs", len(samples), len(chain), len(starts))
    return [(chain[i], answers[i]) for i in starts[-2:]]


if __name__ == '__main__':
    check_moves()
    preceding_slices()
    native(trace(), side=10, permission=permits)
