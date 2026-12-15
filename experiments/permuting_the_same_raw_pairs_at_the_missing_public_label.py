"""Can a mere rematching of the same public coordinates move a hard choice?

The small literal source contains only regular labels and candidate ranks,
without any spare ranks. The larger tests retain the original cross counts.
"""
from collections import Counter
from itertools import combinations, product
from types import SimpleNamespace

from crossing_an_easy_public_partition_by_one_new_direction import (
    choose, image, labels, make, matches, outputs, parity, verify, public_rows,
    read_source, HashBody, binary_rank,
)


def masks(base, change, first, size, m):
    """All labels are linear combinations of paired D,Z names."""
    B = list(base)
    shift = 1 if change else 0
    for j in range(size):
        i = first+j
        target = first + (j+shift) % size
        B[i] = (1 << i) | (1 << (m+target))
    return tuple(B)


def budget(A, B, d):
    m = len(A)
    assert len(B) == m
    for rows in A, B:
        assert all(mask.bit_count() == 2 for mask in rows)
        assert sum(rows) == (1 << (2*m))-1
        assert binary_rank(rows) == m
    assert binary_rank((*A, *B)) == m+d
    assert sum((x ^ y).bit_count() for x, y in zip(A, B)) == 2*d+2


def regular_masks(y, size):
    """For a noncandidate, force the rotated test to fail.
    If this segment of Y is all zero, introduce a jump; else stay zero."""
    return 0 if y & ((1 << size)-1) else 2


def prefix_masks(w, size):
    """The outgoing parity differences equal w iff w has even weight."""
    z = 0
    for j in range(1, size):
        z |= parity(w & ((1 << j)-1)) << j
    return z


def typed():
    """A program bit moves by swapping partners across two program rows.
    Its ignored row is reserved for the long cycle. All slots are used."""
    status = Counter()
    cycles = 0
    for d in range(1, 7):
        width = d+2  # leading one, d witness bits and the parity check
        def test(u, w):
            # The first two genuine program bits control which markers live.
            return not parity(w) and (u >> (1+2*(w & 1))) & 1
        chart = make(5, d+1, test)
        m = chart.m
        slot = tuple((1 << j) | (1 << (m+j)) for j in range(m))
        # Test the truth tables for every local regular and candidate value.
        for word in range(1 << (d+1)):
            for candidate in (False, True):
                z = prefix_masks(word, d+1) if candidate else regular_masks(word, d+1)
                rotates = (z >> 1) | ((z & 1) << d)
                assert ((word ^ z ^ rotates) == 0) == (candidate and not parity(word))
                cycles += 1
        for program in range(4):
            A = list(slot)
            a = 0
            for i in (1, 3):
                if program >> (i//2) & 1:
                    a |= 3 << i
                    for j in range(width):
                        s, t = i*width+j, (i+1)*width+j
                        A[s], A[t] = (1 << s) | (1 << (m+t)), (1 << t) | (1 << (m+s))
            B = masks(A, True, 1, d+1, m)
            budget(A, B, d)
            q = tuple(2*row+int(i == 0) for i, row in enumerate(B))
            eqs = image(A, q)
            assert m-len(eqs) == d and any(a & 1 for a in eqs)
            for w in range(1 << (d+1)):
                assert matches(eqs, 1+2*w) == (not parity(w))
            old, new = {}, {}
            for rank in range(chart.region, chart.spare):
                y, payload, bit = chart.unprogrammed(rank)
                w = payload >> 1
                z = 2*prefix_masks(w, d+1)
                for i in (2, 4):
                    z |= payload << (i*width)
                x = (y ^ z) | (z << m)
                target = outputs(A, x)
                assert (target, bit) == chart.activate(a, rank)
                if not target:
                    old[w] = rank
                if matches(q, x):
                    assert target == 1+2*w and chart.guide(target) == bit
                    new[w] = rank
            truth = {w for w in range(1 << (d+1)) if test(a, w)}
            assert old == {w: chart.region+(a << (d+1))+w for w in truth}
            assert new == {w: chart.region+((a+1) << (d+1))+w for w in truth}
            assert set(old.values()).isdisjoint(new.values())
            status[tuple(sorted({w & 1 for w in truth}))] += 1
    print("typed charts", status.total(), sorted(status.items()), "local cycles", cycles)


def literal_source(secret):
    """A compact no-filler instance. D is 1..7, Z is 8..14, tap 15.
    Candidate 16, witness 17, check bit 18, Y second witness column 19.
    Wire 20 is the validity failure flag. The remaining gates are unique.
    """
    rows = set()

    def add(*row):
        assert len(set(map(abs, row))) == len(row)
        if len(row) == 3:
            rows.add(tuple(sorted(row, key=abs)))
            return
        p = next(i for i in (16, 1, 2) if i not in map(abs, row))
        add(*row, p)
        add(*row, -p)

    def gate(out, i, j, operation):
        for a, b in product(range(2), repeat=2):
            add(-i if a else i, -j if b else j, out if operation(a, b) else -out)

    def copy(cond, out, value):
        add(-cond, out, -value)
        add(-cond, -out, value)

    for i in (8, 9, 11, 12, 13, 14):
        add(-i)
    add(16, -17)
    add(16, -18)
    add(-16, -7)
    gate(3, 10, 19, lambda x, y: x ^ y)
    gate(20, 17, 18, lambda x, y: not (x == secret == y))
    for out, i, j in ((21, 1, 17), (22, 1, 18), (23, 20, 17), (24, 20, 18)):
        gate(out, i, j, lambda x, y: x & y)
    for out, val in ((2, 21), (19, 22), (4, 20), (5, 23), (6, 24),
                     (10, 17), (15, 17)):
        copy(16, out, val)

    gate(25, 2, 19, lambda x, y: not (x | y))
    gate(26, 2, 5, lambda x, y: x | y)
    gate(27, 26, 7, lambda x, y: x and not y)
    copy(-16, 10, 25)
    copy(-16, 15, 27)
    for out, i, j in ((28, 1, 4), (29, 5, 6), (30, -25, 7), (31, 28, 29)):
        gate(out, i, j, lambda x, y: x | y)
    add(16, 30, 31)
    return sorted(rows)


def propagate(rows, known):
    """Any extension is forced. Return None if inconsistent."""
    given = known.copy()
    while True:
        before = len(given)
        for clause in rows:
            if any(given.get(abs(i)) == (i > 0) for i in clause):
                continue
            left = [i for i in clause if abs(i) not in given]
            if not left:
                return None
            if len(left) == 1:
                i, = left
                given[abs(i)] = int(i > 0)
        if len(given) == before:
            assert set(given) == set(range(1, 32))
            return sum(v << (i-1) for i, v in given.items())

def literal_rows(secret):
    cnf = literal_source(secret)
    assert all(len(row) == len(set(map(abs, row))) == 3 for row in cnf)
    A = tuple((1 << j) | (1 << (7+j)) for j in range(7))
    B = masks(A, True, 1, 2, 7)
    budget(A, B, 1)
    records = {}
    for y in range(128):
        raw = {name: (y >> i) & 1 for i, name in enumerate((1, 2, 19, 4, 5, 6, 7))}
        x = propagate(cnf, {**raw, 16: 0})
        if not y:
            assert x is None
            continue
        assert outputs(A, x) == y
        assert (x >> 14) & 1 == int(y < 64 and bool(y & 18))
        assert outputs(B, x) != 1
        records[y-1] = x
    for u, w, p in product(range(2), repeat=3):
        x = propagate(cnf, {1: u, 16: 1, 17: w, 18: p})
        assert x is not None
        y = (1+2*w+4*p)*(u+8*int(not (p == w == secret)))
        assert outputs(A, x) == y
        assert (x >> 14) & 1 == w
        if y:
            assert w == int(y < 64 and bool(y & 18))
        records[127+4*u+2*w+p] = x
    assert len(records) == len(set(records.values())) == 135
    assert all(1 <= sum(outputs(A, x) == y for x in records.values()) <= 2
               for y in range(1, 128))
    assert [r for r, x in records.items() if not outputs(A, x)] == [127+3*secret]
    assert [r for r, x in records.items() if outputs(B, x) == 1] == [131+3*secret]
    return cnf, A, B, records


def minimum_cost():
    """Nearest rearrangements with a new direction, same names and
    nonzero RHS. Identify systems up to permuting whole equations."""
    _, A, _, _ = literal_rows(0)
    records = [literal_rows(c)[-1] for c in (0, 1)]
    histogram = Counter()
    exact = []
    for i, j in combinations(range(7), 2):
        for mode in (0, 1):
            B = list(A)
            swap = (1 << (7+i)) | (1 << ((7 if not mode else 0)+j))
            B[i] ^= swap
            B[j] ^= swap
            budget(A, B, 1)
            for k in range(7):
                q = tuple(2*v+int(k == index) for index, v in enumerate(B))
                proj = image(A, q)
                assert len(proj) == 6 and any(e & 1 for e in proj)
                hits = [[r for r, x in table.items() if matches(q, x)] for table in records]
                histogram[tuple(sum(r >= 127 for r in group) for group in hits)] += 1
                if hits == [[131], [134]]:
                    exact.append((i, j, mode, k))
    assert histogram.total() == 294 and exact == [(1, 2, 0, 0)]
    print("five pin changes", sorted(histogram.items()), "complete transfer", exact)


def print_both(secret):
    cnf, A, B, records = literal_rows(secret)
    p = HashBody(31, cnf)
    shape = SimpleNamespace(n=p.n, old=p.old, mark=p.mark)
    histories = {}
    for moved, flip in product(range(2), repeat=2):
        active = B if moved else A
        equations = tuple((row << 1) | (moved if j == 0 else 0)
                          for j, row in enumerate(active))
        h = p.history(7, 4, list(equations)+[0]*(p.q-8), 1 << 15, flip)
        arms = public_rows(p, None, h)
        actual = read_source(shape, arms[0])
        assert set(cnf) == actual
        # The public gate relation for wire 20 exposes the desired orientation.
        allowed, = [b for b in (0, 1) if all(any((lit < 0) ^ bool(b if abs(lit) != 20 else 0)
                      for lit in clause) for clause in actual
                      if set(map(abs, clause)) == {17, 18, 20})]
        assert allowed == secret
        received = tuple(t-1 for _, t, _ in arms[0][:p.prefix])
        assert received == h and arms[0][p.mark:] == arms[1][p.mark:]
        histories[moved, flip] = received
        if moved:
            diff = [i for i in range(p.prefix) if received[i] != histories[0, flip][i]]
            assert diff == [12, 53, 54, 85, 86]
            assert set(labels(7, image(A, equations))) == {1, 7}
            lookup = lambda y: [x for x in records.values() if outputs(A, x) == y]
            chart = SimpleNamespace(m=7, reserve=64, d=2, h=1,
                                    guide=lambda y: int(y < 64 and bool(y & 18)))
            prediction, calls = choose(chart, A, equations, lookup, flip=flip)
            assert calls == 1 and prediction == (allowed ^ flip)
        rank = 127+4*moved+3*allowed
        x = records[rank]
        assert matches(equations, x)
        assert p.verified(x) and parity(p.field.tag(x, p.t) & (1 << 15)) == allowed
        for bit in (0, 1):
            full = p.complete(h, bit, [x])
            assert verify(p, h, bit, arms[bit], full) == (bit == (allowed ^ flip))
        print("literal", len(cnf), p.n, len(p.base), "secret,moved,flip", secret, moved,
              flip, "rank", rank, "old Y", outputs(A, x), "two original returns checked")
        del arms


if __name__ == "__main__":
    typed()
    minimum_cost()
    for value in (0, 1):
        print_both(value)
