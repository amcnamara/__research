"""Finite geometry used in the two compulsory priority tests on the ordered Hall host."""

from collections import Counter
from itertools import combinations

from check_companion_deletions_at_the_side_four_hall_punctures import (
    FULL, edges, prices, word_catalogue,
)


def collinear(bits):
    points = [divmod(e.bit_length() - 1, 4) for e in bits]
    return any(len(set(axis)) == 1 for axis in zip(*points))


def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x


def check_axes():
    words, masks = word_catalogue()
    need = dict(zip(words, masks, strict=True))
    menu, price = prices(need, 16)
    assert price[FULL] == 8 and len(menu[FULL]) == 56
    board = tuple(edges(FULL))
    assert all(price[FULL ^ e] == 7 for e in board)
    pairs = [FULL ^ e ^ f for e, f in combinations(board, 2) if collinear((e, f))]
    triples = [t for t in combinations(board, 3) if collinear(t)]
    assert len(pairs) == 48 and len(triples) == 32
    forced = {}
    for d in pairs:
        assert price[d] == 6
        axis = [x for x in submasks(d) if price[x] == 6]
        assert len(axis) == 12
        (forced[d],) = set.intersection(*(menu[x] for x in axis))
    assert len(set(forced.values())) == 48
    linked = {frozenset((x, y)) for x, y in combinations(pairs, 2) if price[x & y] == 6}
    strong = {frozenset((x, y)) for x, y in combinations(pairs, 2)
              if (x & y).bit_count() == 13 and collinear(edges(FULL ^ (x & y)))}
    assert strong <= linked and (len(strong), len(linked)) == (96, 312)

    # A local word legal at all three punctures makes two strongly linked
    # doubles tight, or a triangle of pairwise linked doubles tight.
    patterns = Counter()
    for t in triples:
        holes = [FULL ^ a ^ b for a, b in combinations(t, 2)]
        assert all(frozenset(pair) in strong for pair in combinations(holes, 2))
        for word in set.intersection(*(menu[FULL ^ e] for e in t)):
            doubles = {FULL ^ e ^ f for e in t for f in edges(need[word]) if collinear((e, f))}
            assert doubles <= forced.keys()
            if any(frozenset(pair) in strong for pair in combinations(doubles, 2)):
                patterns['line'] += 1
            else:
                assert any(all(frozenset(p) in linked for p in combinations(triangle, 2))
                           for triangle in combinations(doubles, 3))
                patterns['triangle'] += 1

    rectangles = Counter()
    for w in words:
        tiles = [set(t) for t in triples if not sum(t) & ~need[w]]
        if need[w].bit_count() == 4:
            assert len(tiles) == 4 and all(x & y for x, y in combinations(tiles, 2))
        else:
            assert len(tiles) == 2 and not tiles[0] & tiles[1]
            cross = [FULL ^ e ^ f for e in tiles[0] for f in tiles[1] if collinear((e, f))]
            assert len(cross) == 3 and all(frozenset(p) in linked for p in combinations(cross, 2))
        assert set.union(*tiles) == set(edges(need[w]))
        rectangles[need[w].bit_count()] += 1
    assert rectangles == {4: 8, 6: 48}
    print('Doubles, common six descendants per double, strong and linked pairs',
          len(forced), 12, len(strong), len(linked))
    print('Legal local words on three collinear punctures and all rectangles', patterns, rectangles)

    # A connected set of three edges uses four or more vertices.
    def connected_three(group):
        return sum(collinear(t) for t in combinations(group, 2)) >= 2
    connected = [t for t in combinations(board, 3) if connected_three(t)]
    for t in connected:
        incident = sum(e for e in board if any(collinear([e, f]) for f in t))
        assert all(r & incident for r in masks)
    forbidden = [sum(t) for t in connected]
    census = Counter(x.bit_count() for x in range(FULL+1)
                     if all(x & t != t for t in forbidden))
    assert max(census) == 5
    print('Connected triples and counts of possible cheap sets by size', len(connected), census)
    for w in (31, 55):
        domain = [x for x in range(FULL+1) if x & need[w] != need[w]]
        print('Required edges, residual masks, positive, prices six/seven',
              need[w].bit_count(), len(domain), sum(bool(menu[x]) for x in domain),
              sum(price[x] == 6 for x in domain), sum(price[x] == 7 for x in domain))


def check_overfull():
    # Two fours, rows first. All lower-left permissions, no upper-right.
    count = Counter()
    for vertices in combinations(range(16), 9):
        rows = [i for i in vertices if i < 8]
        cols = [i - 8 for i in vertices if i >= 8]
        if min(rows) // 4 < max(cols) // 4:
            continue
        side = min(rows) // 4
        assert max(cols) // 4 == side
        local = [i % 4 for i in rows if i // 4 == side]
        local += [4 + i % 4 for i in cols if i // 4 == side]
        assert len(local) >= 5
        word = sum(1 << v for v in local[:5])
        lifted = ((word & 15) << (4*side)) | ((word >> 4) << (8+4*side))
        lifted |= 15 << (8 if side else 4)
        assert lifted.bit_count() == 9
        required = {(i, j) for i in rows for j in cols if i // 4 == j // 4}
        new = {(i, j) for i in range(8) for j in range(8) if i // 4 == j // 4
               and lifted >> i & 1 and lifted >> (j+8) & 1}
        assert new and new <= required
        count[len(local)] += 1
    print('Actual legal nine-name reports over the full two-block host by local size', count)


if __name__ == '__main__':
    check_axes()
    check_overfull()
