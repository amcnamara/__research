"""The rooted mixed grid and a surviving all-lines restriction of the free pair."""

from base64 import b64decode
from collections import Counter
from itertools import combinations, product
from zlib import decompress

from check_eleven_hall_runs_on_two_free_three_by_three_blocks import local_laws
from check_the_seventeenth_hall_run_on_eleven_per_shore import labels, turn
from check_two_peak_rows_and_three_columns_below_the_hall_doubles import (
    FULL, PRICE, ROOT, collinear, edges,
)


TABLE = decompress(b64decode(
    'eNrVU0EOxCAIfII/0Cf7z8aLXms3u8AakOIebGOzmaQqw5iBSnU5EJLXu+SrA8COY7QSU0LT8I4zSygYP6uJiR/A'
    'KQoNICJDK0V6tuVQHE47Ig1gs+yX+KxcJN/frbl5datbe2v1ct2SPfD78rJrq9Vcl67W7q4Vn1XLF8Y9PxDgDZA7'
    '58QRI1/qavV5skavxeKqu1L3k2r5v2cm9Jr6l/NvhuH8zgl9Qi27tiFGXbPYu2Zs/YT+75S8AVuD7Zk='))


def cycles(m):
    # A low edge of a fixed direction at two neighboring values of the
    # other coordinate would give two adjacent cheap punctures.
    def choices(n):
        return [s for s in range(1 << n)
                if not any((s >> j) & (s >> ((j+1)%n)) & 1 for j in range(n))]
    high, per_column = [], []
    for n in (3, m):
        per_column.append(choices(n))
    count = isolated = 0
    for horizontal in product(per_column[0], repeat=m):
        for vertical in product(per_column[1], repeat=3):
            count += 1
            high.clear()
            for i, j in product(range(3), range(m)):
                if not horizontal[j] >> i & 1:
                    high.append((i*m+j, i*m+(j+1)%m))
                if not vertical[i] >> j & 1:
                    high.append((i*m+j, ((i+1)%3)*m+j))
            # Each high edge identifies the words at its two corners.
            used = {v for e in high for v in e}
            seen = {high[0][0]}
            while True:
                prev = len(seen)
                for a, b in high:
                    if a in seen or b in seen:
                        seen.update((a, b))
                if len(seen) == prev:
                    break
            assert seen == used
            assert len({a//m for a, b in high if a//m == b//m}) >= 2
            assert len({a%m for a, b in high if a%m == b%m}) >= 2
            isolated += len(used) != 3*m
    assert count == (4096 if m == 3 else 87808)
    print('Triangle against cycle, patterns and cases with isolated corners',
          m, count, isolated)


def mixed():
    need, _, _ = local_laws()
    shapes = Counter()
    for required in need.values():
        cells = list(edges(required))
        ij = [divmod(e.bit_length()-1, 3) for e in cells]
        degree = [sum((i == a) ^ (j == b) for a, b in ij) for i, j in ij]
        assert degree == [2]*len(cells) and len(cells) in (3, 4)
        shapes[len(cells)] += 1
    _, rank = labels()
    # labels() is already restricted to the ff77 cone.
    assert turn(ROOT) == 0xffee
    assert rank[ROOT] == rank[0xf777] == 7
    print('Local required-cycle sizes and ranks at D and T', shapes, rank[ROOT], rank[0xf777])


def overfull(a, b, word, t):
    # Take as many later rows or earlier columns as necessary. The actual
    # overfull local choice stays visible in the full (9+t)-set.
    n = 8+t
    start = 0 if word > 0 else 4
    local = abs(word)
    rows = (local & 15) << start
    cols = (local >> 4) << start
    assert local.bit_count() >= 5
    slack = n+1-local.bit_count()
    for k in range(start+4, n):
        if slack:
            rows |= 1 << k
            slack -= 1
    cols |= (1 << slack)-1
    assert slack <= start
    assert rows.bit_count()+cols.bit_count() == n+1
    assert ((rows >> start) & 15) | (((cols >> start) & 15) << 4) == local
    for row in range(n):
        if rows >> row & 1:
            allowed = ((1 << 8)-1 if row >= 8 else
                       (15 | (((b >> (4*(row-4))) & 15) << 4)) if row >= 4 else
                       (a >> (4*row)) & 15)
            assert not cols & ~allowed
    return rows | (cols << n)


def check_lines():
    p = (FULL ^ 1, FULL ^ 16, FULL ^ 256)
    axis = [x for x in range(65536) if any(not x & ~g for g in p)
            and PRICE[x] == 6 and collinear(edges(x ^ FULL))]
    d = [x for x in axis if x.bit_count() == 14]
    t = [x for x in axis if x.bit_count() == 13]
    assert (len(d), len(t), len(axis)) == (15, 13, 28)
    all_masks = list(p)+d+t
    raw = dict(zip(product(all_masks, repeat=2),
                   ((flag & 15, -w if flag & 16 else w)
                    for w, flag in zip(TABLE[::2], TABLE[1::2], strict=True)), strict=True))
    special = p[0], p[0]
    assert raw[special] == (15, 252)
    for a, b in product(p, repeat=2):
        assert raw[a, b][0] == 15
    meets = [(a & p[0], p[0]) for a in p[1:]] + [(p[0], b & p[0]) for b in p[1:]]
    assert {raw[g] for g in meets} == {(14, -236)}
    # Linked doubles cannot both be cheap against all three punctures.
    links = 0
    for a, b in combinations(d, 2):
        if PRICE[a & b] == 6:
            for reverse in (False, True):
                assert max(raw[(y, x) if reverse else (x, y)][0]
                           for x, y in product((a, b), p)) == 15
                links += 1
    assert links == 114
    for (a, b), (level, w) in raw.items():
        assert 14 <= level <= 15
        if level == 14 and (a if w > 0 else b) in p:
            bit = (a if w > 0 else b) ^ FULL
            i, j = divmod(bit.bit_length()-1, 4)
            assert not abs(w) & ((1 << i) | (16 << j))
    children = {a: [b for b in all_masks if not b & ~a] for a in all_masks}
    comparisons = 0
    for switches in range(3):
        # On the two-switch test raise the exceptional corner at either
        # singleton setting, making its source indirect. All names stay fixed.
        names = {g: overfull(*g, w, switches) for g, (_, w) in raw.items()}
        for z in range(1 << switches):
            def level(g, on):
                return raw[g][0]+on.bit_count()+int(
                    g == special and switches == 2 and on.bit_count() == 1)
            for a, b in raw:
                for c, e in product(children[a], children[b]):
                    for z2 in range(z+1):
                        if z2 & ~z or (a, b, z) == (c, e, z2):
                            continue
                        assert level((a, b), z) >= (level((c, e), z2)
                                                     + (names[a,b] != names[c,e]))
                        comparisons += 1
    print('Line inputs, overfull words, linked tests, comparisons through two switches',
          len(raw), sum(abs(w).bit_count() > 5 for _, w in raw.values()), links, comparisons)
    print('Level census and words at exceptional corner and four meets',
          Counter(k for k, _ in raw.values()), hex(names[special]), hex(names[meets[0]]))


if __name__ == '__main__':
    mixed()
    cycles(3)
    cycles(4)
    check_lines()
