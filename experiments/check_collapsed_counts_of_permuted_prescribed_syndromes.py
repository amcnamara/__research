"""Compare two unordered certificates on the actual shuffled cubic matrix."""
from collections import Counter
from itertools import permutations, product

import numpy as np

from check_two_shore_relabellings_of_a_protected_regular_bit import (
    cube, MiniDecoder, read, read_bit, rows_of, scramble, small_layout, syndrome,
)
from reading_a_marked_syndrome_from_an_unordered_affine_inventory import (
    coeff, encoded, small_chart, span_cost,
)


def eliminate(rows, addresses, p):
    """Generic sparse XOR elimination. Pack independent RHS in the low bits."""
    n = len(rows)
    raw = np.zeros(n, dtype=np.uint32)
    assert 1 <= len(addresses) <= 32
    for i, rhs in enumerate(addresses):
        raw |= np.frombuffer(rhs, dtype=np.uint8).astype(np.uint32) << i
    pivots = [None]*n
    for cols, y in zip(rows, raw):
        value = int(y)
        row = set(map(int, cols))
        while row:
            j = max(row)
            row.remove(j)
            if pivots[j] is None:
                pivots[j] = tuple(row), value
                break
            old, rhs = pivots[j]
            row.symmetric_difference_update(old)
            value ^= rhs
        else:
            assert value == 0
    d = 0
    for j, eq in enumerate(pivots):
        if eq is None:
            pivots[j] = 1 << (len(addresses)+d)
            d += 1
        else:
            cols, value = eq
            for i in cols:
                value ^= pivots[i]
            pivots[j] = value
    for cols, y in zip(rows, raw):
        a, b, c = cols
        assert pivots[a] ^ pivots[b] ^ pivots[c] == int(y)
    grouped = Counter(pivots)
    mark = pivots[p]
    print("written rows, nullity, packed forms", n, d, len(grouped), flush=True)
    for i in range(len(addresses)):
        def unpack(f):
            return ((f >> len(addresses)) << 1) | ((f >> i) & 1)
        counts = Counter()
        for f, copies in grouped.items():
            counts[unpack(f)] += copies
        yield counts, unpack(mark)


def ambiguity():
    forms = (1, 2, 3)
    def at(t, a, b, c):
        return (coeff(a, b, c) & t).bit_count() % 2

    def orbit(t):
        return {sum(at(t, *([a]*(3-i) + [b]*i)) << i for i in range(4))
                for a, b in permutations(forms, 2)}

    def image(t, u=0):
        return encoded(tuple(2*((t >> i) & 1)+((u >> i) & 1) for i in range(4)))

    reps = [t for t in range(16) if t == min(orbit(t))]
    assert reps == [0, 1, 2, 6, 7, 11]
    assert [image(t)[2] for t in reps] == [0, 8, 16, 18, 14, 18]
    assert image(6) == image(11) == Counter({0: 30, 2: 18})
    assert all(at(6, x, x, x) == 0 and at(11, x, x, x) == 1 for x in forms)
    assert all(image(6, u) != image(11, u) for u in orbit(1))
    print("shared GL orbits and active weights", [(orbit(t), image(t)[2]) for t in reps])


def written():
    m, kernel = small_layout()
    canonical = rows_of(m)
    rows, p, _, pc = scramble(canonical, m.marker, 88717)
    assert p == 1 and m.size == 1130296 and m.t == 141287
    shift = np.frombuffer(m.lift(kernel), dtype=np.uint8)
    assert int(shift.sum()) == 299846 and shift[m.marker]
    active = shift[m.fixed:m.finish].reshape(16, m.k, 3)
    assert int(active.sum()) == 18*m.k > 2*m.t
    cases = []
    addresses = []
    for u, flip in product(range(5), range(2)):
        if u == 4:
            w = np.zeros(m.size, dtype=np.uint8)
            target = w[m.fixed:m.finish].reshape(16, m.k, 3)
            for i, j in np.argwhere(active[:, 0, :])[:10]:
                target[i, :m.t//10, j] = 1
        else:
            w = np.frombuffer(m.lift(cube(2, u)), dtype=np.uint8)
        w[m.marker] ^= flip
        actual = np.empty_like(w)
        actual[pc] = w
        other = np.empty_like(w)
        other[pc] = w ^ shift
        rhs = syndrome(rows, actual)
        assert int(actual.sum()) <= m.t < int(other.sum())
        assert syndrome(rows, other) == rhs and actual[p] != other[p]
        assert read(rows, rhs, p, {}) is None
        answer = int(actual[p])
        native = syndrome(canonical, w)
        assert read(canonical, native, m.marker, {}) == (None if u == 4 else answer)
        assert read_bit(m, native, MiniDecoder(2), {}) == answer
        cases.append((u, answer, int(actual.sum())))
        addresses.append(rhs)
    assert len({bytes(a) for a in addresses}) == len(cases)
    for (u, answer, w), (counts, mark) in zip(cases, eliminate(rows, addresses, p), strict=True):
        a, b = {}, {}
        chart = small_chart(counts, mark, a)
        span = span_cost(counts, mark, b)
        assert span == answer and b["rank"] == 3
        assert b["lower bounds"][answer] <= w
        assert b["lower bounds"][1-answer] > m.t
        assert chart in {None, answer} and (u == 4 or chart == answer)
        print("u, weight, chart, span", u, w, chart, span, a, b, flush=True)


if __name__ == "__main__":
    ambiguity()
    written()
