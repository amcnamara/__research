"""Binary Pfaffian closures of ternary tables and local-operator ranks."""

from itertools import combinations
from random import Random


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return list(pivots.values())


def pfaffian(rows, chosen):
    selected = (row & chosen for i, row in enumerate(rows) if chosen >> i & 1)
    return int(len(basis(selected)) == chosen.bit_count())


def completed(table):
    return sum(((table >> x) & 1) << (x | ((x.bit_count() % 2) << 3))
               for x in range(8))


def chart(table, n):
    flip = (table & -table).bit_length() - 1
    rows = [0] * n
    for i, j in combinations(range(n), 2):
        if table >> (flip ^ (1 << i) ^ (1 << j)) & 1:
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return rows, flip


def assembled(first, second, shared):
    rows = []

    def edge(i, j):
        rows[i] ^= 1 << j
        rows[j] ^= 1 << i

    def connect(i, j, opposite):
        if opposite:
            mid = len(rows)
            rows.append(0)
            edge(i, mid)
            edge(j, mid)
        else:
            edge(i, j)

    flips = []
    for table in (first, second):
        block, flip = chart(completed(table), 4)
        shift = len(rows)
        rows.extend(row << shift for row in block)
        flips.append(flip)
    for i in range(8, 11):
        rows.append(0)
        for j in range(8, i):
            edge(i, j)
    for i in range(shared):
        connect(i, 4 + i, (flips[0] ^ flips[1]) >> i & 1)
    connect(3, 8, flips[0] >> 3 & 1)
    connect(7, 9, flips[1] >> 3 & 1)
    external = [(block * 4 + i, flips[block] >> i & 1)
                for block in range(2) for i in range(shared, 3)]
    return rows, external + [(10, 0)]


def check_network(first, second, shared):
    rows, external = assembled(first, second, shared)
    internal = (1 << len(rows)) - 1 - sum(1 << i for i, _ in external)
    width = 3 - shared
    nonzero = False
    for assignment in range(1 << len(external)):
        word = assignment & ((1 << (2 * width)) - 1)
        flag = assignment >> (2 * width)
        value = 0
        if flag == word.bit_count() % 2:
            left = (word & ((1 << width) - 1)) << shared
            right = (word >> width) << shared
            for common in range(1 << shared):
                value ^= (first >> (left | common)) & (second >> (right | common)) & 1
        chosen = internal
        for j, (i, flip) in enumerate(external):
            if ((assignment >> j) & 1) ^ flip:
                chosen |= 1 << i
        assert value == pfaffian(rows, chosen)
        nonzero |= bool(value)
    rank = len(basis(row for i, row in enumerate(rows) if internal >> i & 1))
    assert nonzero == (rank == internal.bit_count())


def check_operators(copies):
    n = 3 * copies
    occupied = [sum(7 << (3 * j) for j in range(copies) if mask >> j & 1)
                for mask in range(1 << copies)]
    current = [sum(1 << x for x in occupied)]
    dims = [1]
    word_masks = [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]
    for _ in range(2 * copies):
        new = []
        for v in current:
            for i, ones in enumerate(word_masks):
                new.extend(((v & ones) >> (1 << i), (v & ~ones) << (1 << i)))
        current = basis(current + new)
        dims.append(len(current))
    jumps = [1] + [b - a for a, b in zip(dims, dims[1:])]
    expected = [1]
    for _ in range(copies):
        coeffs = [0] * (len(expected) + 2)
        for j, x in enumerate(expected):
            for k, y in enumerate((1, 6, 1)):
                coeffs[j + k] += x * y
        expected = coeffs
    assert jumps == expected
    return jumps


if __name__ == "__main__":
    allowed = []
    for table in range(1, 256):
        q = sum(((table >> x) & (table >> (7 ^ x)) & 1) for x in range(4)) % 2
        tensor = completed(table)
        rows, flip = chart(tensor, 4)
        correct = all((tensor >> x & 1) == pfaffian(rows, x ^ flip) for x in range(16))
        assert correct == (q == 0)
        if correct:
            allowed.append(table)
    assert len(allowed) == 135
    rng = Random(321)
    for shared in range(4):
        for _ in range(120):
            check_network(rng.choice(allowed), rng.choice(allowed), shared)
    print("255 nonzero ternary tables; 135 admissible; 480 assembled networks")
    for copies in range(1, 4):
        print(f"COPY^{copies} jumps: {check_operators(copies)}")
