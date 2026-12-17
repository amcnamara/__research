"""Charge one joint choice on many independently reweighted output slots.

Use --print for a direct physical read of both protected words. Input table
slots have fixed locations throughout. The stored response and the circuit
using a fresh selector are compared before seeing the generated extensions.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from twisting_the_reserved_measurement_by_public_sign_tables import (
    admissible, bit, boxes, folded, project, signed_pair, signs, table, tap)


def independent():
    # All pairs of selectors over the alphabet of size two and every
    # possible table. The joint multiplier may change with the selector.
    answers = np.array([[i >> (2*j) & 3 for j in range(4)] for i in range(256)])
    cols = {}
    for a in range(1, 4):
        f = np.array([1, -1, 1, signs(a & 1)])
        blocks = np.array([signs(j & a) for j in range(4)])[answers]*f
        cols[a] = list(map(int, boxes(blocks.reshape((-1, 2, 2)))))
    changed = 0
    for a, b in product(cols, repeat=2):
        ab = Counter(zip(cols[a], cols[b]))
        for x, y in product((8, 16), repeat=2):
            ok = (ab[x, y]*256 == cols[a].count(x)*cols[b].count(y))
            assert ok == (a != b)
        joint = Q(sum((x*y)**3 for x, y in zip(cols[a], cols[b])), 256*16**6)
        assert (joint == Q(9, 16)**2) == (a != b)
        changed += a == b
    print("public tables, selector pairs, repeated failures", 256, 9, changed)


def simultaneous():
    # Exact obstruction to appending a third row. The condition refers to
    # a set of whole selectors, not the marginal projections of this set.
    elems = range(8)
    spans = {tuple(sorted(table([a, b]))) for a, b in product(elems, repeat=2) if a*b and a != b}
    assert len(spans) == 7
    stats = Counter()
    for left, right in product(spans, repeat=2):
        blocked = {(a, b, y, z) for a, b, y, z in product(elems, elems, range(2), range(2))
                   if a in left or b in right}
        stats[len(blocked)] += 1
        # 193 arbitrary bad rows must therefore permit extension.
        assert len(blocked) == 192
        assert {x[0] for x in blocked} == set(elems)
        assert {x[1] for x in blocked} == set(elems)
    print("two planes, blocked count including two free bits", sorted(stats.items()))


Q0, B = 3, 3
D = Q0*B
N = 3*D


def one_hot(word):
    return sum(1 << (i*Q0+a) for i, a in enumerate(word))


def clauses(x, y, signs0):
    pins = one_hot(x) | (one_hot(y) << D)
    rules = []
    for i in range(2*D):
        v = 1 << i
        r, s = [1 << ((i+j) % (2*D)) for j in (1, 2)]
        rules += [(v | r | s, (v & ~pins) | b) for b in table([r, s])]
    for j, a, b, c in product(range(B), range(Q0), range(Q0), range(Q0)):
        u = (1 << (Q0*j+a)) | (1 << (D+Q0*j+b))
        w = 1 << (2*D+Q0*j+c)
        rules.append((u | w, u if signs0[j, a, b] >> c & 1 else u | w))
    return rules


def read(rules):
    # A fixed layout reads only pin signs and terminal signs at the
    # q^3 slots. Use the same circuit on all later selectors.
    pins = sum((1 << i) & ~rules[4*i][1] for i in range(2*D))
    result = pins
    for support, f in rules[8*D:]:
        pair = support & ((1 << (2*D))-1)
        active = int(pins & pair == pair)
        result |= active*(support & ~f)
    return result


def old_test(tags):
    total = 0
    pos = set()
    for x, y in product(product(range(Q0), repeat=B), repeat=2):
        rules = clauses(x, y, tags)
        word = read(rules)
        assert word >> (2*D) == sum(int(tags[j, a, b]) << (j*Q0)
                                      for j, (a, b) in enumerate(zip(x, y)))
        assert all(d.bit_count() == 3 and word & d != f for d, f in rules)
        # Exactly one slot constrains each output after the pin tests.
        hits = Counter(d >> (2*D) for d, f in rules[8*D:]
                       if f & word & ((1 << (2*D))-1) == d & ((1 << (2*D))-1))
        assert sorted(hits.values()) == [1]*D
        total += 1
        pos.add(word >> (2*D))
    print("pins, old names, clauses, terminal patterns", total, N, len(rules), len(pos))


def truth(tags):
    x, y = (2, 0, 1), (0, 1, 2)
    rows = clauses(x, y, tags)
    answer = read(rows)
    rng = Random(8312)
    layout = [[rng.getrandbits(N+1) for _ in range(5)] for _ in range(5)]
    for j, r in enumerate(folded(layout)):
        layout[j][1] ^= bit(r & (2*answer+1)) ^ int(j == 0)
    h = admissible()
    with patch.object(tap, "PAD", 16), patch.object(
            tap, "make_source", lambda: ([], tap.X[1], 1, 8)):
        _, _, fields = tap.build(h, seed=742)
    packed = [fields[tap.X[z & 7]][z >> 3] for z in range(32)]
    success, live, baseline, asked = 0, 0, 0, 0
    for u in range(1 << D):
        changed = [layout[0], layout[1][:-1] + [layout[1][-1] ^ (u << (2*D+1))]] + layout[2:]
        z = project(folded(changed), 2*read(rows)+1)
        assert z == 1 ^ (2*bit(u & (answer >> (2*D))))
        # Use the lowest changed diagonal at the computed address.
        out = packed[z] & -packed[z]
        if not u:
            asked = out
        if packed[z].bit_count() == 4:
            live += 1
            success += bit(packed[z] & out)
            baseline += bit(packed[z] & (packed[1] & -packed[1]))
    assert live == success == 2*baseline == 1 << D
    print("reserved, distinct, selected, frozen, first mask", 1 << D, live, success, baseline, asked)
    if "--print" not in argv:
        return

    original, relabel = tap.build, tap.relabel
    exposed, got = {}, []

    def collect(h, seed):
        builder, true, seen = original(h, seed)
        assert seen == fields
        exposed["cells"] = [builder.tags[i, i] for i in range(8)]
        return builder, true, seen

    def measure(v, perm):
        word = relabel(v, perm)
        got.append(tap.bit(word, perm[exposed["cells"][asked.bit_length()-1]]))
        return word
    with patch.object(tap, "generator", lambda: h), patch.object(
            tap, "build", collect), patch.object(tap, "relabel", measure):
        signed_pair(rows, N, answer, layout, 1)
    assert sorted(got) == [0, 1]
    print("physical single-site cut", got)


if __name__ == "__main__":
    independent()
    simultaneous()
    gen = Random(5399)
    tags = {p: gen.getrandbits(Q0) for p in product(range(B), range(Q0), range(Q0))}
    old_test(tags)
    truth(tags)
