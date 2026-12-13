"""Two switch layers on the same six-block masks.

This comparison refutes a pointwise transfer on one high triple.
An additional projection outside that comparison excludes the table.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from check_two_levels_before_the_last_hall_puncture import D, P, Q, F, KEEP, payment
from check_the_price_gap_on_six_free_hall_blocks import COST, WORDS, host, lift, set_bits
from check_one_missing_prefix_on_six_aligned_hall_pairs import LOSS

ALLOWED = host([3]*6+[1])
SWITCH = lift(19, 18, 1, 3)
H, LEFT, RIGHT = [lift(19, 15, 3, w) for w in (57, 54, 46)]
U, V = [lift(19, 0, 3, w) for w in (54, 46)]
UNPAID = (P, P, P, Q, P)
NEIGHBOR = (P, P, P, Q, Q)
MEET = (P, P, P, Q, D)
BASE = (D,)*5
BITS = (P, Q)
TERMS = (P, Q, D)
PAID = KEEP - {UNPAID}


def le(small, large):
    return all(not g & ~h for g, h in zip(small, large, strict=True))


@cache
def legal(masks, word):
    return word.bit_count() == 20 and all(
        ALLOWED(masks, i, j) for i, j in combinations(set_bits(word), 2))


def label(m, z, enabled):
    """m is the prefix; z is the sixth mask."""
    if z == F:
        if m not in KEEP and le(m, UNPAID):
            return (27, SWITCH) if enabled else (26, RIGHT)
        if m == UNPAID:
            return (28, SWITCH) if enabled else (27, RIGHT)
        return (28, H) if enabled or m in KEEP else (27, H)
    choice = U if m[0] == P else V
    if z == Q and m in PAID:
        return 27, choice
    if enabled:
        return (27, SWITCH) if z == P else (26, RIGHT)
    if z == Q:
        return 26, RIGHT
    if z == P and m in KEEP:
        return 26, choice
    return 25, LEFT


def make_table():
    # Include every partial prefix with a retained extension.
    early = {m for m in product(TERMS, repeat=5) if any(le(m, v) for v in KEEP)}
    partial = {(D, u, v, w, D) for u, v in product(TERMS, repeat=2) for w in (D, Q)}
    late = KEEP | partial | {MEET}
    table = {m+(F, s): label(m, F, s) for m in early for s in (0, 1)}
    table.update({m+(z, s): label(m, z, s)
                  for m in late for z in TERMS for s in (0, 1)})
    assert (len(early), len(late), len(table)) == (240, 49, 774)
    return table


def comparisons(table):
    stats = Counter()
    for gs, (k, w) in table.items():
        assert legal(gs, w)
        floor = sum(COST[g] for g in gs[:6])+gs[-1]
        assert floor+(gs[5] == F) <= k <= floor+3
        for hs, (h, v) in table.items():
            if le(hs, gs):
                assert h+(w != v) <= k, (gs, k, w, hs, h, v)
                stats["pairs"] += 1
                stats["voluntary"] += w != v and legal(hs, w)
    assert stats == {"pairs": 21924, "voluntary": 5030}
    print("States, comparisons", len(table), stats)


def earlier(table):
    payment({UNPAID})
    for x in KEEP:
        a, w = table[x+(F, 1)]
        assert (a <= 27 or w == H) == (x in PAID)
        assert all(not legal(x+(z, 1), H) for z in BITS)
    for i, j in combinations(range(5), 2):
        # In every pair a partial prefix can force H on every
        # retained extension in the enabled layer.
        m = tuple(Q if k in (i, j) else D for k in range(5))
        assert table[m+(F, 1)] == (28, H)
        assert all(x in PAID for x in KEEP if le(m, x))
    assert tuple(a & b for a, b in zip(UNPAID, NEIGHBOR)) == MEET
    for m in (MEET, BASE):
        assert table[m+(F, 1)] == (27, SWITCH)
        assert table[m+(F, 0)] == (26, RIGHT)
    # Both deletion orders on every paid terminal. At P the
    # intermediate answer is different in either order.
    times = Counter()
    for m, z in product(PAID, BITS):
        for order in (((F, 0), (z, 0)), ((z, 1), (z, 0))):
            path = [table[m+d] for d in ((F, 1),)+order]
            times[z, order[0][0] == F] += 1
            assert [k for k, _ in path] == [28, 27+(order[0][0] == F), 26+(z == Q)]
            assert path[1][1] == (H if order[0][0] == F else
                                  SWITCH if z == P else path[2][1])
    assert set(times.values()) == {29}
    print("Paid paths by last hole and switch first", times)


def pointwise(table):
    def shade(w):
        return next(i for i, (_, g) in enumerate(LOSS) if w not in WORDS[g])
    assert shade(54) != shade(46)
    for fixed in (D, Q):
        heights = Counter()
        for u, v, z in product(BITS, repeat=3):
            test = (D, u, v, fixed, D, z)
            heights[table[test+(1,)][0], table[test+(0,)][0]] += 1
            used = set()
            for x in PAID:
                parent = x+(z,)
                if not le(test, parent):
                    continue
                options = {table[parent+(s,)][1] for s in (0, 1)} - {SWITCH}
                only, = options
                used.add(only)
            assert used == {U, V}
        assert heights == {(27, 25): 4, (26, 26): 4}
        print("Incompatible ordinary choices on every assignment", fixed, heights)

    # A separate triple rules out extending this particular table.
    possible = []
    for row in product(BITS, repeat=3):
        test = (D,)+row+(D, P)
        above = {table[m+(P, 0)] for m in PAID if le(test, m+(P,))}
        assert all(k == 26 for k, _ in above)
        if len(above) <= 1:
            possible.append(row)
    assert possible == [(P, P, P)]
    print("Possible disabled highs on triple 2,3,4 at P", possible)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    witness = make_table()
    comparisons(witness)
    earlier(witness)
    pointwise(witness)
