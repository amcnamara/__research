"""Compare two unordered certificates on the actual shuffled cubic matrix."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

import numpy as np

from check_two_shore_relabellings_of_a_protected_regular_bit import (
    cube, MiniDecoder, read, read_bit, rows_of, scramble, small_layout, syndrome,
)
from reading_a_marked_syndrome_from_an_unordered_affine_inventory import (
    coeff, component_cost, encoded, small_chart, span_cost,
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
        d = {}
        assert component_cost(counts, mark, d) == answer
        assert d["minimum"] == b["lower bounds"]
        assert d["ranks"] == {1: 1201, 2: 1}
        assert chart in {None, answer} and (u == 4 or chart == answer)
        print("u, weight, chart, span", u, w, chart, span, a, b, flush=True)


def fano(r):
    """Seven binary points per plane. The first port is shared around a cycle."""
    assert r > 1 and r % 4 == 0
    rows = []
    for i in range(r):
        for a, b, c in combinations(range(1, 8), 3):
            if a ^ b ^ c == 0:
                start = (i+1) % r if (a, b, c) == (1, 2, 3) else i
                rows.append((7*start+a-1, 7*i+b-1, 7*i+c-1))
    for k in range(7*r, 12*r, 4):
        rows.extend(combinations(range(k, k+4), 3))
    a = np.array(rows, dtype=np.int32)
    assert len(a) == 12*r and np.all(np.bincount(a.ravel()) == 3)
    return a


def exact_inventory_test():
    rng = Random(817005)
    for _ in range(256):
        d = rng.randrange(1, 8)
        f = rng.randrange(2, 2 << d)
        count = Counter([f]+[rng.randrange(2 << d) for _ in range(127)])
        best = [129, 129]
        for x in range(1 << d):
            setting = 2*x+1
            bit = (f & setting).bit_count() & 1
            cost = sum(m for g, m in count.items() if (g & setting).bit_count() & 1)
            best[bit] = min(best[bit], cost)
        a, b = {}, {}
        component_cost(count, f, a)
        assert a["minimum"] == best
        span_cost(count, f, b, limit=rng.randrange(1, d+1))
        assert all(lo <= cost for lo, cost in zip(b["lower bounds"], best))
    print("arbitrary affine inventory checks", 256)


def block_test(r=128):
    native = fano(r)
    rows, p, _, pc = scramble(native, 0, 84361)
    n, t = len(rows), len(rows)//8
    assert r+3*(n.bit_length()-2) < t
    x = np.zeros(n, dtype=np.uint8)
    y = x.copy()
    y[pc[:7*r:7]] = 1
    y[pc[1:7*(r//2):7]] = 1
    assert y[p] and int(y.sum()) == t
    cases = [syndrome(rows, w) for w in (x, y)]
    for answer, (counts, mark) in enumerate(eliminate(rows, cases, p)):
        a, b = {}, {}
        assert span_cost(counts, mark, a) is None and a["rank"] == 1
        assert component_cost(counts, mark, b) == answer
        assert b["ranks"] == {2: r}
        assert b["minimum"] == ([0, 4*r] if not answer else [4*r-t, t])
        print("Fano mark, budget", answer, t, a, b, flush=True)


if __name__ == "__main__":
    ambiguity()
    exact_inventory_test()
    block_test()
    written()
