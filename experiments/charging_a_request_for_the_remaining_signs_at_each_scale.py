"""Querying a fixed store after measuring two groups of old table signs.

The numerical control uses two letters in GF(8), four odd powers and
schoolbook multiplication. The asymptotic gate count in the note uses a
linear-rank multiplication tensor, with the same low/high grouping.
"""
from itertools import product
from math import prod
from random import Random
from sys import argv

import numpy as np

from mixing_every_unseen_set_before_the_public_address_measurements import (
    bit, dense, folded, prefix, verify_reduced_one)


def times(x, y):
    v = 0
    for i in range(3):
        if (y >> i) & 1:
            v ^= x << i
    for i in [1, 0]:
        if v >> (3+i) & 1:
            v ^= 11 << i
    return v


class Group:
    def __init__(self, first, index, clauses):
        self.wires = []

        def wire(i, j, op=int.__xor__):
            k = first+len(self.wires)
            assert i != j and max(i, j) < k
            scope = (1 << i) | (1 << j) | (1 << k)
            for a, b in product(range(2), repeat=2):
                clauses.append((scope, (a << i) | (b << j) | ((op(a, b)^1) << k)))
            self.wires.append((i, j, k, op))
            return k

        def square(u):
            return [u[0], u[2], wire(u[1], u[2])]

        def products(u, v):
            return [wire(i, j, int.__and__) for i, j in product(u, v)]

        def sum_at(p, ix):
            s = p[ix[0]]
            for j in ix[1:]:
                s = wire(s, p[j])
            return s

        # Variable 3 is a known one, variable 0 a known zero.
        start = 12+3*index
        x = list(range(start, start+3))
        sq = square(x)
        xc = [wire(i, 0) for i in x]
        raw = products(xc, sq)
        cube = [sum_at(raw, t) for t in output_sets()]
        low = [x, cube]
        high = [[3], [wire(i, 0) for i in square(sq)]]
        self.measured = first+len(self.wires)
        for hi in high:
            for lo in low:
                products(lo, hi)
        self.end = first+len(self.wires)
        self.slots = x + list(range(first, self.end))
        self.values = []
        for a in range(8):
            w = (1 << 3) | (1 << 10) | (a << start)
            for i, j, k, op in self.wires:
                w |= op(w >> i & 1, w >> j & 1) << k
            self.values.append(w ^ (1 << 3) ^ (1 << 10))
            block = w >> self.measured
            assert block < 1 << 24
            # Omit the products with zero in the first high multiplier.
            block = (sum(((block >> j) & 1) << (3*(j%3)+9*(j//3))
                         for j in range(6)) | ((block >> 6) << 18))
            # Compare the four decoded outputs with repeated multiplication.
            y = a
            for j in range(4):
                val = sum(bit((block >> (9*j)) & sum(1 << l for l in t)) << i
                          for i, t in enumerate(output_sets()))
                assert val == y
                y = times(times(y, a), a)


def output_sets():
    # Coordinates of a product modulo X^3+X+1.
    return [[0, 5, 7], [1, 3, 5, 7, 8], [2, 4, 6, 8]]


def setup():
    rng = Random(19517)
    clauses, n, truth, active = dense(6, rng)
    left = Group(n, 0, clauses)
    right = Group(left.end, 1, clauses)
    fixed = (1 << 3) | (1 << 10)
    values = [[fixed | v | w for w in right.values] for v in left.values]
    for a, b in product(range(8), repeat=2):
        x = values[a][b]
        assert all(x & r != f for r, f in clauses) == (x % (1 << n) == truth)
    # The store reads the six active clauses. No selector enters the request.
    v = sum((1 ^ (clauses[active+j][1] >> (12+j))) << j for j in range(6))
    assert v == truth >> 12
    n = right.end
    assert len(set(left.slots + right.slots)) == len(left.slots + right.slots)
    parts = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
    actual = values[v & 7][v >> 3]
    for j, row in enumerate(folded(parts)):
        parts[j][0] ^= bit(row & (1+2*actual)) ^ int(j == 0)
    return n, clauses, actual, parts, (left, right), v


def independent(group):
    # Each word is a linear functional of the 24 measured coefficients.
    words = [v >> group.measured for v in group.values]
    assert words[0] == 0
    combos = {0}
    for word in words[1:]:
        assert word not in combos
        combos |= {v ^ word for v in combos}
    assert len(combos) == 128
    columns = [sum(((w >> j) & 1) << a for a, w in enumerate(words)) for j in range(24)]
    span = {0: 0}
    for j, col in enumerate(columns):
        if col not in span:
            span.update({v ^ col: c | (1 << j) for v, c in span.items()})
    assert set(span) == set(range(0, 256, 2))
    for z, row in span.items():
        assert [bit(row & w) for w in words] == [(z >> j) & 1 for j in range(8)]
    return list(span.values())


def query(groups, v, row, g):
    # g missing bits after the final one-bit answer. Start by sending
    # everything except g+1 bits, then form the requested parity.
    leave = ([1, 1], [1, 2], [2, 2], [3, 2], [3, 3])[g-1]
    incoming = 0
    requests = []
    base = (row & 1) ^ bit((row >> 1) & ((1 << 3) | (1 << 10)))
    for i, (group, d) in enumerate(zip(groups, leave, strict=True)):
        letter = v >> (3*i) & 7
        if d < 3:
            known = (letter >> d) << d
            incoming += 3-d
            packet = [bit((row >> 1) & group.values[known+j]) for j in range(1 << d)]
        else:
            packet = [(row >> (slot+1)) & 1 for slot in group.slots]
        requests.append(packet)

    # Only the packets and the old print are needed on the responding side.
    reply = 0
    for i, (group, d) in enumerate(zip(groups, leave, strict=True)):
        letter = v >> (3*i) & 7
        if d < 3:
            reply ^= requests[i][letter % (1 << d)]
        else:
            reply ^= bit(sum(b << j for b, j in zip(requests[i], group.slots, strict=True))
                         & group.values[letter])
    assert incoming + 1 == 6-g
    return base ^ reply, sum(map(len, requests))

def histories():
    # The two 3-bit groups have one fixed sign and seven fair signs apiece.
    # Follow a single selector through a two-request adaptive protocol.
    # Each packet is one bit. The old side knows only the preceding packets.
    a, b = np.indices((8, 8)).reshape((2, -1))
    targets = np.arange(128) * 2
    rows = (1-2*((targets[:, None] >> np.arange(8)) & 1))
    S = (rows[:, None, a]*rows[None, :, b]).reshape((-1, 64))
    # An arbitrary fixed sign and a selector with non-coordinate histories.
    S *= 1-2*((3*a*b+a+b) >> 2 & 1)
    point = 37
    first = [(a+b) >> 2 & 1, (a ^ (5*b)) % 3 == 1]
    def second(i, j, observed):
        return ((a+observed)*b+2*i+a) >> (j+1) & 1
    def reached(i, j):
        y = second(i, j, first[i][point])
        return (first[i] == first[i][point]) & (y == y[point])

    cells = np.array([reached(i, j) for i, j in product(range(2), repeat=2)])
    assert len({tuple(c) for c in cells}) == 4
    totals = S @ cells.T
    sizes = cells.sum(axis=1)
    for d in range(1, 5):
        pairs = prod(range(1, 2*d, 2))
        # Check Jensen tensorization even for these nonrectangular cells.
        for j, size in enumerate(sizes):
            assert sum(int(t)**(2*d) for t in totals[:, j]) <= (
                len(S)*int(size)**d*pairs**2)
    req = (S[:, 3] < 0).astype(int)
    reply = np.array([first[i][point] for i in req], dtype=int)
    choice = 2*req + (S[np.arange(len(S)), 5+reply] < 0)
    assert set(choice) == set(range(4))
    post = totals[np.arange(len(S)), choice]
    assert np.all(cells[choice, point])
    # Choosing the partition by the fresh sign always gets bias one.
    # Its old reply is only one bit, but the partition must be identified.
    leaked = S == S[:, [point]]
    assert np.all(abs((leaked*S).sum(axis=1)) == leaked.sum(axis=1))
    assert len(np.unique(np.packbits(leaked, axis=1), axis=0)) == len(S)
    certain = (abs(totals) == sizes).sum(axis=0)
    print("cell sizes and counts of bias one", sizes.tolist(), certain.tolist())
    print("two requests vs free sign choice, through one selector",
          int((abs(post) == sizes[choice]).sum()), len(S))


def main():
    n, old, x, parts, groups, selector = setup()
    histories()
    choices = list(map(independent, groups))
    root = folded(parts)[0]
    assert len(choices[0])*len(choices[1]) == 16384
    costs = []
    for g in range(1, 6):
        total = 0
        used = set()
        for r, s in product(*choices):
            row = root ^ (r << (groups[0].measured+1)) ^ (s << (groups[1].measured+1))
            answer, cost = query(groups, selector, row, g)
            used.add(cost)
            assert answer == bit((1+2*x) & row)
            total += answer
        assert len(used) == 1 and total == 8192
        costs.append(used.pop())
    print("old names and clauses, feedback for deficits 1 to 5, frozen matches",
          n, len(old), costs, total)
    tag, _ = query(groups, selector, root, 2)
    assert tag == 1
    law, labels = prefix(tag)
    if "--print" in argv:
        verify_reduced_one(old, n, x, parts, law, labels)


if __name__ == "__main__":
    main()
