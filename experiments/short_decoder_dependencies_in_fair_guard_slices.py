"""A large binary decoder kernel need not supply two sparse prefix lifts."""
from itertools import combinations
from math import comb

from fair_selector_mass_on_the_cubic_graph import linear
from sidon_interfaces import multiply, rank


def extend(rows_count, columns):
    n = len(columns)
    # Remove redundant rows, preserving the kernel, then add unit rows.
    candidates = [sum(((c >> i) & 1) << j for j, c in enumerate(columns))
                  for i in range(max(map(int.bit_length, columns)))]
    rows = []
    for w in candidates + [1 << j for j in range(n)]:
        if rank(rows + [w]) > len(rows):
            rows.append(w)
        if len(rows) == rows_count:
            break
    return [sum(((w >> j) & 1) << i for i, w in enumerate(rows)) for j in range(n)]


def small():
    raw = []
    for x in range(64):
        power = 1
        column = 0
        for i in range(4):
            column |= power << (6*i)
            power = multiply(power, x, 6, 67)
        raw.append(column)
    columns = extend(32, raw)
    assert rank(columns) == 32
    words = [sum(1 << i for i in w) for d in range(3) for w in combinations(range(64), d)]
    for table in [raw, columns]:
        assert len({linear(table, w) for w in words}) == len(words)
    print("initial rank, extended rank, distinct sparse values", rank(raw), rank(columns), len(words))
    # Same raw rank and length as extended, 32 duplicate pairs instead.
    twins = [1 << (j//2) for j in range(64)]
    assert rank(twins) == 32
    assert sum(linear(twins, w) == 0 for w in words) == 33
    # Two disjoint independent slices, no crossing effects when all flags are free.
    assert rank(twins[::2]) == rank(twins[1::2]) == 32


def large():
    m, b, r = 65536, 4096, 64
    l = (m-1).bit_length()
    assert 2*r*l <= 2*b <= m
    label_cap = sum(comb(m, j) for j in range(r)) + 2*sum(comb(m, j) for j in range(1, 2*r+1))
    assert label_cap < 1 << (b//2-1)
    assert (m << 48) == 1 << r
    print("large bound only, prefix list bits, deleted mass at most 2^-48", label_cap.bit_length())


if __name__ == "__main__":
    small()
    large()
