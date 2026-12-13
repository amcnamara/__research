"""Check a finite residual table and a contradiction at an omitted meeting input."""

from base64 import b64decode
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from zlib import decompress

from check_the_two_first_hall_reports_on_ordered_blocks import (
    FULL, collinear, edges, prices, submasks, word_catalogue,
)

# Increasing 16-bit masks on both axes, A first. One byte is the level
# plus 16 for a B report. The other byte is the local five-set.
TABLE = (
    b"eNqtVcGR6yAMrQBcAbSQDtKCO9gOdi+e2TZcQArwYYdSljsF5BCPL+5gn5BlIGDn/9mdN5JBAaEnhKIm"
    b"1YTOtIxIjOMRa+ONJ62jxQJdb6dndL0Z1EDaDtaLDb7eyQtmPq6BL9LwAMkhfrfZwJq+YuPz9SQ79KpX"
    b"0jwzk5kkapNxgSAu0jqzGWe+deTZ4viX4OhrjcgHPQjTnVPBsMlxYag7jWWO3Ht7A5MH9F3d9YLc3xn6"
    b"Aiyce6wUyX3NNFazmnnGkJHYtnt0pS+CnezUvkc92BtmUWTVlpmdN2L2pGuOPM44zhai4YEYZhxxHqwV"
    b"x2PYGJee4/lL7ss6tpGvck+Kq0Rxf8sm2T3W+Sor/xWea6J+NwIV1Bf0LgwetW0xroGEkL9tQy8m7O84"
    b"6IBIQl6/OC1YB5nYbrwK/LbrGFNlUE00VnDWQ7smyk7ze45/5avF8fQmQ5Kzui/fo7ltdY/1vAa57xVe"
    b"tbog95f/qXv9iOc/6NS9Vi+MOKpq9Rhl3bNFz3pM7+p3dV9lr5Ev5VKf4DG+gRF/mTebQ74WtkW7p7HE"
    b"JX2GdfxF7iJQTSuu75T7vvLlkNc1yot8aVfkK/+FvmsOjiWPUTiiFwaJYec4JhvHpYOgW+Prg4cu6iyq"
    b"6dU9x37phR/hjGP2hv+J48mZt7qvQlN9XZKt5JLwZO9bvkpbGVfRJT4SbOFZfbCkEa1hHVdfSU58zQm8"
    b"D/XljUNfJVtPc3pD9koScegr5yO+kEXUm35jG/rTNYfZOj19zbf5wp5P+jfvxvaNqDfqSqkmEroxjyvL"
    b"/Hjk67m+dj+e9iSUvpo9Z4k1ke5xPMKZr4OaKPb/AIcdA7k="
)


def read_table(axes):
    data = decompress(b64decode(TABLE))
    assert sha256(data).hexdigest() == 'd6828c7b8d8ecd37190925993dfc3e6d04725a7d0fbd165dd39ee53f77c68bc3'
    assert len(data) == 2*len(axes)**2
    records = ((h % 16, -w if h >= 16 else w) for h, w in zip(data[::2], data[1::2], strict=True))
    return dict(zip(product(axes, repeat=2), records, strict=True))


def aligned(g):
    return collinear(edges(FULL ^ g))


def check():
    menu, price = prices(dict(zip(*word_catalogue(), strict=True)), 16)
    # The first column of each block is the lost rectangle. Retain
    # all collinear masks of price >= 6 missing at least one such cell.
    residual = [g for g in range(65536) if price[g] >= 6 and g & 0x1111 != 0x1111]
    axes = [g for g in residual if aligned(g)]
    assert (len(residual), len(axes)) == (164, 38)
    data = read_table(axes)
    assert len(data) == 1444
    below = {g: [h for h in axes if not h & ~g] for g in axes}
    common = {g: set.intersection(*(menu[h] for h in submasks(g) if price[h] == 6))
              for g in axes if price[g] == 6}
    comparisons = 0
    for (x, y), (rank, word) in data.items():
        assert word in menu[x] or -word in menu[y]
        assert price[x] + price[y] + int(min(price[x], price[y]) == 6) <= rank <= 15
        for u, v in product(below[x], below[y]):
            level, report = data[u, v]
            assert level + (report != word) <= rank
            comparisons += (u, v) != (x, y)
        if rank == 13:
            assert word in common[x] or -word in common[y]
    # All capped pairs agree upon meeting in price six on each
    # coordinate if at least one intersection is still an anchor.
    capped = [k for k in data if data[k][0] == 13]
    meets = 0
    for (x, y), (u, v) in combinations(capped, 2):
        if (price[x & u] == price[y & v] == 6 and (aligned(x & u) or aligned(y & v))):
            assert data[x, y][1] == data[u, v][1]
            meets += 1
    singles = [g for g in axes if price[g] == 7]
    doubles = [g for g in axes if g.bit_count() == 14]
    for side in range(2):
        def rank_of(a, b):
            return data[(b, a) if side else (a, b)][0]
        for three in combinations(singles, 3):
            assert aligned(three[0] & three[1] & three[2])
            tight = [d for d in doubles if all(rank_of(d, p) <= 14 for p in three)]
            assert not any(aligned(a & b) for a, b in combinations(tight, 2))
            assert not any(all(price[a & b] == 6 for a, b in combinations(t, 2))
                           for t in combinations(tight, 3))
    print('Residual masks, collinear masks, positive pairs and counts at each cap',
          len(residual), len(axes), len(data), Counter(l for l, _ in data.values()))
    print('Strict comparisons and compatible price-six meets', comparisons, meets)

    # At this omitted input there can be no compatible level and word.
    x, y = 0x6ff6, 0xfffe
    assert x in residual and x not in axes and y in axes
    assert price[x] == 6 and price[y] == 7
    assert data[0xeffe, y] == (14, 236) and not x & ~0xeffe and 236 not in menu[x]
    forced = set()
    for a, b in ((0xfff6, 0xffee), (0xeffe, 0xfff8)):
        assert not x & ~a and not b & ~y
        assert price[b] == 6 and aligned(b)
        level, label = data[a, b]
        assert level == 13
        forced.add(label)
    assert forced == {110, -206}
    print('Level 13 would require two different reports at', hex(x), hex(y), sorted(forced))


if __name__ == '__main__':
    check()
