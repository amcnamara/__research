"""A single pin changes the fourth moment on the actual measured columns.

Two three-bit letters use all the independently signed values in the
grouped print. Nine controlled cross products suffice at order four.
--print compares every signed clause and verifies four full words.
"""
from array import array
from itertools import combinations, product
from math import comb
from random import Random
from sys import argv
from unittest.mock import patch

from charging_a_request_for_the_remaining_signs_at_each_scale import (
    bit, folded, prefix, query, setup)
from mixing_every_unseen_set_before_the_public_address_measurements import (
    late, signed_pair, tap)


def old_instance(split, gate, selector):
    n, old, x, _, groups, v = split
    clauses = old.copy()
    pin = n
    clauses.append(((1 << pin) | 3, (1 ^ gate) << pin))
    n += 1
    w = ((1 << 3) | (1 << 10) | groups[0].values[selector & 7]
         | groups[1].values[selector >> 3] | (gate << pin))

    def add(i, j):
        nonlocal n, w
        k = n
        n += 1
        for a, b in product(range(2), repeat=2):
            clauses.append(((1 << i) | (1 << j) | (1 << k),
                            (a << i) | (b << j) | ((1 ^ (a*b)) << k)))
        w |= ((w >> i) & (w >> j) & 1) << k
        return k

    left = [add(pin, 12+j) for j in range(3)]
    cross = n
    for i in left:
        for j in range(15, 18):
            add(i, j)
    assert all(w & a != z for a, z in clauses) == (selector == v)
    if v == selector:
        assert w % (1 << pin) == x
    return clauses, n, w, cross


def relations(split, s):
    # Vary the actual coefficients on the grouped and new product names.
    measured = sum(((1 << 24)-1) << g.measured for g in split[4])
    vec = []
    for a in range(64):
        _, n, w, start = old_instance(split, s, a)
        assert n-start == 9
        vec.append(w & (measured | (511 << start)))
    assert len(set(vec)) == 64
    return sum(not (a ^ b ^ c ^ d) for a, b, c, d in combinations(vec, 4))


def test():
    split = setup()
    names, _, _, _, groups, selector = split
    before, after = (relations(split, s) for s in range(2))
    assert before == comb(8, 2)**2 and after == 0
    both = [old_instance(split, s, selector) for s in range(2)]
    (old, n, x, start), (alt, k, y, other) = both
    assert k == n and start == other
    assert sum(u != w for u, w in zip(old, alt, strict=True)) == 1

    rng = Random(19394)
    parts = [[rng.getrandbits(n+1) for _ in range(5)] for j in range(5)]
    # Force the reduced comparison at addresses 1 and 0. Old coefficients
    # and all but one share are kept. The asymptotic proof uses fair rows.
    for j, row in enumerate(folded(parts)):
        parts[j][0] ^= bit(row & (1+2*x)) ^ int(j == 0)
        parts[j][0] ^= (bit(row & (2*x ^ 2*y)) ^ int(j == 0)) << (1+names)
    for _, _, w, _ in both:
        z = sum(bit(row & (1+2*w)) << j for j, row in enumerate(folded(parts)))
        assert z == int(w == x)
    matches = [0, 0]
    for r in range(512):
        root = folded(parts)[0] ^ (r << (1+start))
        tag, bits = query(groups, selector, root, 2)
        assert bits == 6
        for s, (_, _, w, _) in enumerate(both):
            matches[s] += tag == bit(root & (1+2*w))
    assert matches == [512, 256]
    print("surviving distinct quadruples off and on", before, after)
    print("old width and clauses, six-bit request matches", n, len(old), matches)

    if "--print" not in argv:
        return

    original = tap.rename
    first = array('i')
    differences = []

    def compare(n, clauses, generator):
        perm, rows = original(n, clauses, generator)
        if not first:
            first.extend(z for clause in rows for z in clause)
        else:
            stream = (z for clause in rows for z in clause)
            for j, (a, b) in enumerate(zip(first, stream, strict=True)):
                if a != b:
                    assert a == -b
                    differences.append(j)
        return perm, rows

    def compile_late(_h, seed):
        with patch.object(late, "PAD", tap.PAD):
            printer, truth = late.circuit(400, source=tap.make_source)
        seen[:] = [printer.tags[j, j] for j in range(8)]
        return printer, truth, {w: [labels[i]]*4 for i, w in enumerate(tap.X)}

    relabel = tap.relabel

    def record(w, perm):
        v = relabel(w, perm)
        observed.append(tap.packed(v, [abs(perm[j]) for j in seen]))
        return v

    for s, (clauses, _, w, _) in enumerate(both):
        law, labels = prefix(1-s)
        seen, observed = [], []
        with patch.object(tap, "generator", lambda: late.H), patch.object(
                tap, "build", compile_late), patch.object(
                tap, "rename", compare), patch.object(tap, "relabel", record):
            signed_pair(clauses, n, w, parts, 1-s)
        assert observed[0] ^ observed[1] == labels[1-s]
        hits = sum(hi-lo for i, (lo, hi) in enumerate(zip(
            [0]+law.cdf[:-1], law.cdf, strict=True))
            if bit(i & observed[0]) != bit(i & observed[1]))
        assert 2*hits > law.cdf[-1]
    assert len(differences) == 1
    print("changed literal offset in common order", differences[0])


if __name__ == "__main__":
    test()
