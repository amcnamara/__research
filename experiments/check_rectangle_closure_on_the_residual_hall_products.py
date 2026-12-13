"""The high-price residual Hall products and a repaired first-square table."""

from base64 import b64decode
from collections import Counter
from hashlib import sha256
from itertools import product
from zlib import decompress

from check_the_two_first_hall_reports_on_ordered_blocks import (
    FULL, edges, prices, word_catalogue,
)
from check_partial_levels_on_the_two_punctured_hall_faces import aligned


# Independent finite witness for the 38 collinear masks plus 6ff6.
# Byte order as in check_partial_levels_on_the_two_punctured_hall_faces.
TABLE = (
    b"eNqtVrFu2zAQ/QJSP9DjL3js0I/QBwjV2qGwFqOd8g8eMwSdOxTxEnhIkd2DwWwpEKObYAMSvBjw0LHv"
    b"7khTsuQ0LYoHnsjj8fiO5J1tt/TVrCyk3ULW1ECuuG+35oPCLSA/sSZbUkMeFt69l/GEMGd3tKCFPWYT"
    b"sxqHeBtoXUNL9qa+2aq/BmzqN59ZvhK+gxrej1S6I+TRAXGPUazsIVtqUw16W+bGMZ7kLvYvR8pRjUYa"
    b"zm08UtVmc/ie95lhvFOA0S5yY284e9/n5jbM7Jxb31uXU4q0j/5q0wBt+DZUG47jMViq7qO+HdV1I402"
    b"0RLcKrMwVee9AWYdLCdUQG5f9FYlaPQJcc0QydvofB3OrWVgjzZxozysfDZ7zOx73pZn3NoE5aaehnCN"
    b"a7Ilt3j66b2NYRgp46VI1Vv0yOsd8jM2fWXj7405RURuej768tWbasK5FQnuWpjdmO+IMccbvTe1K9Aa"
    b"U3NOukbtMS54xNCVNHdzvgmz7kK8zUxhZwz6Ze4g76Rfq65rPRwj3mu7ZskNa8DJvlPernAFZCP9JsQ4"
    b"414cYbwWxBfyErd73k/b67jZb+BWJ25Up53dvbuBlEb1BW61gns8q7u/HonvcI4mMetj7qbs0bHmQppT"
    b"S22i9zH3w7jtzneqTZOsTm+3sb4baZiv9R5sFWuxVr7uqdhWZrS/U925N6mmk3infwt+U5dhbs0UkV+Z"
    b"qeUegAi/SBZ5jJ7x2qFTaabZMlgES+mp1JEfh5zRgZBj3OBNtOLVW6+NJVXEtfZHOFdvYZlBcutlvY+5"
    b"yDhVJM/nxpK/6D3YB5Yh0sAkycTNeNooq8SNmsgtMUwrLJ8Zc7vNWP6Rmzu/U7lzG29eOJxeWGenvjfV"
    b"aqQRwnBQVy9V8jC771f3Pjd3FWum1E2Jj+Uw0vHaq6c/DvfknkzFkkE5qmhOucslJw72J79+/mq88LXB"
    b"b8JGM0ZqcSn/kSpb8u8CzWiGX+eSZraEbLl/ap1Rt5eAFRVhndnxangUbsxRs072bwNv4Wb3sfYqN9c/"
    b"N/x/g4xZ/NZszKN65j0YtNcRHXhPbQropkknK1pT2hPkvD6edsoV49yE/Tm3SmzKMFv+T/xbXbqE3xs+"
    b"S8E="
)


def rectangle(mask):
    """Round the absent cells outward to their smallest rectangle."""
    cells = [divmod(bit.bit_length() - 1, 4) for bit in edges(FULL ^ mask)]
    rows, columns = ({point[i] for point in cells} for i in (0, 1))
    return FULL ^ sum(1 << (4 * r + c) for r, c in product(rows, columns))


def slice_masks(price, need, size):
    required = need[{4: 31, 6: 55}[size]]
    return [x for x in range(FULL+1) if price[x] >= 6 and x & required != required]


def check_maps(price, need):
    high = [x for x in range(FULL+1) if price[x] >= 6]
    image = {x: rectangle(x) for x in high}
    for x, y in image.items():
        assert not y & ~x and price[y] == price[x] and image[y] == y
        if x != FULL and not aligned(x):
            assert not aligned(y) and y.bit_count() == 12
    assert all(not image[x] & ~image[y] for x, y in product(high, repeat=2) if not x & ~y)
    print('Full high-price masks by price and closed holes by size',
          Counter(price[v] for v in high), Counter(16-v.bit_count() for v in set(image.values())))
    axes = {}
    for size in (4, 6):
        raw = slice_masks(price, need, size)
        closed = sorted({image[x] for x in raw})
        assert set(closed) <= set(raw)
        squares = {x for x in closed if not aligned(x)}
        assert all(not (x != y and not y & ~x) for x in squares for y in closed)
        axes[size] = (raw, closed, squares)
    for a, b in ((4, 4), (4, 6), (6, 6)):
        x, y = axes[a], axes[b]
        sizes = (len(x[0])*len(y[0]), len(x[1])*len(y[1]), len(x[2])*len(y[2]))
        print('Shapes, original pairs, retained pairs, minimal square pairs, remaining',
              (a, b), *sizes, sizes[1]-sizes[2])
    return axes


def check_repair(menu, price, closed):
    data = decompress(b64decode(TABLE))
    assert sha256(data).hexdigest() == 'bdad4dbad3b69a620cfde7a25e404152bc0b7cab63c3bd7e5b156d1a163fb874'
    axes = sorted(x for x in closed if aligned(x) or x == 0x6ff6)
    assert len(axes) == 39
    values = [(a % 16, -b if a >= 16 else b) for a, b in zip(data[::2], data[1::2], strict=True)]
    report = dict(zip(product(axes, repeat=2), values, strict=True))
    below = {x: [u for u in axes if not u & ~x] for x in axes}
    comparisons = 0
    for (x, y), (level, name) in report.items():
        assert name in menu[x] or -name in menu[y]
        bonus = int(any(price[g] == 6 and aligned(g) for g in (x, y)))
        assert price[x] + price[y] + bonus <= level <= 15
        for a, b in product(below[x], below[y]):
            lower, word = report[a, b]
            assert lower + (word != name) <= level
            comparisons += (a, b) != (x, y)
    assert comparisons == 14863
    sites = [(0xeffe, 0xfffe), (0xfff6, 0xffee), (0xeffe, 0xfff8), (0x6ff6, 0xfffe)]
    repair = [report[z] for z in sites]
    assert repair == [(15, 47), (15, 47), (14, -244), (14, -244)]
    # A chain returning to its first tag, if the table uses such a return.
    turns = 0
    for (x, y), (_, w) in report.items():
        lower = any(w*report[u, v][1] < 0 for u, v in product(below[x], below[y]))
        upper = any(w*t < 0 for (a, b), (_, t) in report.items() if not x & ~a and not y & ~b)
        turns += int(lower and upper)
    print('Repaired table, comparisons, labels and locations of possible returns',
          len(report), comparisons, repair, turns)
    return report


if __name__ == '__main__':
    requirements = dict(zip(*word_catalogue(), strict=True))
    labels, cost = prices(requirements, 16)
    products = check_maps(cost, requirements)
    check_repair(labels, cost, products[4][1])
