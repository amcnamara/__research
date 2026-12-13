"""A lost interior level changes validity of a switch deletion on a finite Hall grid.

No solver needed. Words are positive for the row block, negative for the column
block. Zero denotes the active singleton. The six corner summaries are identical.
"""

from collections import Counter
from itertools import combinations, product

from check_two_peak_rows_and_three_columns_below_the_hall_doubles import (
    MENU, NEED, PEAKS, PRICE, forbidden, with_meets,
)
from check_two_slices_of_the_nineteenth_hall_run import voluntary


A, B = ROWS = PEAKS[:2]
P, Q, R = COLS = PEAKS
LEFT = with_meets(ROWS)
RIGHT = with_meets(COLS)
GRID = tuple(product(LEFT, RIGHT))
CORNERS = tuple(product(ROWS, COLS))
INNER = tuple(v for v in GRID if v not in CORNERS)
EXCEPTION = B, R
SWITCH = 0
VERTICAL = A & B, R
HORIZONTAL = (A, P & Q), (B, P & R), (B, Q & R)

# For each maximal passing upper cheap ideal (12 bits, INNER order), store
# the lower cheap set (18 bits) and one signed word at each lower point.
CERTIFICATES = (
    (0x1cf, 0x003cf, (-55, -55, -55, -115, -87, -87, -55, -55, -55, -115, -87, -87, -87, -87, -87, -87, -87, -87)),
    (0x1db, 0x006db, (-87, -115, -55, -87, -87, -55, -87, -115, -55, -87, -87, -55, -55, -55, -55, -55, -55, -55)),
    (0x38f, 0x0128f, (-55, -55, -55, -115, -87, -115, -87, -55, -87, -115, -87, -115, -55, -55, -55, -87, -87, -55)),
    (0x39b, 0x0129b, (-87, -115, 55, -87, -87, -115, 55, -115, 55, -87, 55, -115, -87, 55, 55, -115, -115, 55)),
    (0x54f, 0x0224f, (-55, -55, -55, -115, -87, -55, -55, -55, -55, -115, -87, -55, -87, -55, -87, -87, -87, -87)),
    (0x55b, 0x0265b, (-87, -115, -55, -87, -87, -55, -87, -55, -55, -87, -87, -55, -55, -115, -55, -55, -55, -55)),
    (0x70f, 0x0720f, (-55, -55, -55, -115, -87, -87, -87, -87, -87, -115, -87, -87, -55, -55, -55, -87, -87, -87)),
    (0x71b, 0x0321b, (-87, -115, 55, -87, -87, 55, 55, 55, 55, -87, 55, 55, -87, -115, 55, -115, -115, -115)),
    (0x8cf, 0x081cf, (-55, -55, -55, -115, -87, -87, -55, -55, -55, -87, -87, -87, -87, -87, -87, -115, -87, -87)),
    (0x8db, 0x080db, (-87, -115, -55, -87, -87, -87, -87, -115, -55, -87, -87, -87, -55, -55, -55, -87, -55, -55)),
    (0xa8f, 0x0908f, (-55, -55, -55, -115, 55, 55, 55, -55, 55, 55, 55, 55, -55, -115, -115, -115, 55, -115)),
    (0xa9b, 0x1909b, (-87, -115, -55, -87, -87, -55, -55, -115, -55, -55, -55, -55, -87, -55, -55, -87, -87, -55)),
    (0xe0f, 0x0f00f, (-55, -55, -55, -115, -87, -87, -87, -87, -87, -87, -87, -87, -55, -55, -55, -115, -87, 118)),
    (0xe1b, 0x1b01b, (-87, -115, 55, -87, -87, 55, 55, 55, 55, 55, 55, 55, -87, -115, 55, -87, -87, 118)),
)


def le(x, y):
    return not (x[0] & ~y[0] or x[1] & ~y[1])


def ideal(mask):
    return frozenset(g for j, g in enumerate(INNER) if mask >> j & 1)


def down(group):
    return frozenset(u for u in GRID if any(le(u, v) for v in group))


def opposite_pairs():
    for row in LEFT:
        for x, y in combinations(COLS, 2):
            yield 0, row, (row, x), (row, y)
    for col in RIGHT:
        yield 1, col, (A, col), (B, col)


def admitted(c):
    return c == down(c) and all(left not in c or right not in c
                                for _, _, left, right in opposite_pairs())


def top(c):
    return {g: (11, -103) if g == EXCEPTION else (9 if g in c else 10, SWITCH)
            for g in GRID}


def bottom(cheap, labels):
    return {g: (8 if cheap >> j & 1 else (10 if g == EXCEPTION else 9), w)
            for j, (g, w) in enumerate(zip(GRID, labels, strict=True))}


def compare(upper, lower):
    for u, (k, w) in upper.items():
        for v, (m, z) in lower.items():
            if le(v, u):
                assert k >= m + int(w != z)


def check_slice(section, z):
    assert set(section) == set(GRID)
    floor = 8+z
    compare(section, section)
    for g, (level, w) in section.items():
        assert floor <= level <= floor+2
        if w == SWITCH:
            assert z
        else:
            x = g[int(w < 0)]
            assert abs(w) in MENU[x]
            if level == floor:
                assert not NEED[abs(w)] & forbidden(x)
    for side, x, p, q in opposite_pairs():
        m, y = section[p]
        k, w = section[q]
        assert max(m, k) > floor
        if max(m, k) <= floor+1 and y and w and (y < 0) == side and (w < 0) == side:
            assert not NEED[abs(y)] & NEED[abs(w)] & forbidden(x)


def blocked(c):
    return VERTICAL in c or set(HORIZONTAL) <= c


def forced_agreement(c):
    """At the lower layer cheap interior points force four high corners to agree."""
    # Both tests deal only with four or five bounded corners. In each step
    # a noncheap meet forces its adjacent bounded corners to share one word.
    fourth = (A & B, P), (A & B, Q)
    if VERTICAL in c:
        # Both of these vertical meets must be high. One of the two
        # horizontal meets in columns P,Q must be high too.
        for row in ROWS:
            yield (*fourth, (row, P & Q))
    if set(HORIZONTAL) <= c:
        # The opposite members of all three horizontal pairs must be
        # high. At least one vertical must also be high.
        for v in fourth:
            yield ((B, P & Q), (A, P & R), (A, Q & R), v)


def check_block(c):
    cases = [meets for meets in forced_agreement(c) if not c.intersection(meets)]
    assert cases
    for meets in cases:
        links = []
        for g in meets:
            assert g not in c
            block = {v for v in CORNERS if le(g, v)}
            assert len(block) == 2 and EXCEPTION not in block
            links.append(block)
        group = set(links[0])
        for _ in links:
            for block in links:
                if group & block:
                    group |= block
        assert set(product(ROWS, COLS[:2])) <= group
    # In either block, the two-point test forces a common word on
    # that rectangle into the core of each of two different peaks.
    for peaks in (ROWS, COLS[:2]):
        cores = [{w for w in MENU[g] if not NEED[w] & forbidden(g)} for g in peaks]
        assert cores == [{55}, {87}]


def verify():
    assert all(PRICE[x] == 4 for x in LEFT+RIGHT)
    assert len(GRID) == 18 and len(INNER) == 12
    all_cases = {ideal(m) for m in range(1 << len(INNER)) if admitted(ideal(m))}
    assert len(all_cases) == 172
    proofs = {ideal(i): bottom(g, words) for i, g, words in CERTIFICATES}
    good = {c for c in all_cases if not blocked(c)}
    assert {c for c in good if not any(c < d for d in good)} == set(proofs)
    bad = all_cases - good
    assert {c for c in bad if not any(d < c for d in bad)} == {
        down((VERTICAL,)), down(HORIZONTAL)}
    counts = Counter()
    for c in all_cases:
        upper = top(c)
        check_slice(upper, 1)
        counts[VERTICAL in c, set(HORIZONTAL) <= c] += 1
        if blocked(c):
            check_block(c)
        else:
            lower = next(t for group, t in proofs.items() if c <= group)
            check_slice(lower, 0)
            compare(upper, lower)
            # The old report remains legal across the voluntary change.
            assert 103 in MENU[R] and lower[EXCEPTION][1] != upper[EXCEPTION][1]
    for p in (VERTICAL, *HORIZONTAL):
        full = down((p,) if p == VERTICAL else HORIZONTAL)
        other = full - {p}
        assert full in bad and other in good
        before, after = top(full), top(other)
        assert all(before[g][1] == after[g][1] for g in GRID)
        assert all(before[g] == after[g] for g in CORNERS)
        assert [g for g in GRID if before[g] != after[g]] == [p]
        print('One interior rank changes', tuple(map(hex, p)), before[p], after[p])
    assert (len(good), len(bad), len(proofs)) == (133, 39, 14)
    print('Allowed upper slices', len(all_cases), 'indicators', sorted(counts.items()))
    print('Admitted, excluded, explicit maximal continuations', len(good), len(bad), len(proofs))


if __name__ == '__main__':
    voluntary()
    verify()
