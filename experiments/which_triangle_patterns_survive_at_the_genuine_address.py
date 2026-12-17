"""Affine clause replacements for local signed triangle patterns.

Each local bit stands for one literal. The general necessity argument is in
the companion note. These checks cover the finite fibers, actual execution
with one extra affine clause, and two ways of pinning the old relation.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from reading_the_genuine_word_by_signed_clause_rank import (
    address, blocks, dot, early, holds, inspect, label, late, linear,
    read, source, span, support, total,
)


def basis(words):
    s = {0}
    for w in words:
        if w not in s:
            s |= {v ^ w for v in s}
    return s


def panel(full):
    edges = list(combinations(range(5), 2))
    if not full:
        edges.pop()
    faces = [sum(1 << j for j, e in enumerate(edges) if set(e) <= set(t))
             for t in combinations(range(5), 3)
             if all(e in edges for e in combinations(t, 2))]
    columns = [sum(1 << j for j, c in enumerate(faces) if c >> i & 1)
               for i in range(len(edges))]
    return edges, faces, columns


def fibers(full=False):
    """Check all singleton witnesses and all toggled pairs on the fibers."""
    edges, faces, cols = panel(full)
    space = basis(cols)
    allrows = (1 << len(faces)) - 1
    assert allrows in space
    for c in cols:
        assert {r for r in space if not r & ~c} == {0, c}
    n = len(edges)
    cuts = {sum(((s >> i ^ s >> j) & 1) << k for k, (i, j) in enumerate(edges))
            for s in range(16)}
    assert len(space) * len(cuts) == 1 << n and len(cuts) == 16
    assert all(not dot(x, r) for x in cuts for r in faces)
    fibers = {s: [] for s in space}
    hist = Counter()
    misses = []
    for x in range(1 << n):
        s = allrows ^ linear(cols, x)
        fibers[s].append(x)
        covered = all(x & r for r in faces)
        passed = s in basis(cols[j] for j in support(x))
        assert not passed or covered
        hist[covered, passed] += 1
        if covered and not passed:
            misses.append(x)
            false = [e for j, e in enumerate(edges) if not x >> j & 1]
            assert len(false) == 5 and all(sum(i in e for e in false) == 2 for i in range(5))

    for s, points in fibers.items():
        if not s:
            continue
        # All inequalities with an affine bit nonconstant on cuts
        # correspond to the masks and their complements on these fibers.
        acceptable = {x for x in points if all(x & r for r in faces)}
        witnesses = set()
        for mask in range(1, 16):
            side = frozenset(x for x in points if dot(mask, x))
            assert len(side) == 8
            for which in [side, frozenset(points)-side]:
                if which <= acceptable:
                    witnesses.add(which)
        assert witnesses == {frozenset(x for x in points if x >> j & 1)
                             for j, c in enumerate(cols) if s == c}

    for i, j in combinations(range(n), 2):
        p = fibers[cols[i] ^ cols[j]]
        for a, b in product(range(2), repeat=2):
            enabled = [x for x in p if x >> i & 1 == a and x >> j & 1 == b]
            assert len(enabled) == 4
            assert all(all(x & r for r in faces) for x in enabled) == bool(a and b)
    print("edges", n, "rank", len(span(cols)), "counts", sorted(hist.items()),
          "misses", misses, flush=True)
    return misses


def force(u, v, z):
    return [tuple(k*s for k, s in zip([u, v, z], signs))
            for signs in product([1, -1], repeat=3) if signs != (1, 1, 1)]


def orientation_example():
    edges, faces, cols = panel(False)
    rows = [tuple(1+i for i in support(c)) for c in faces]
    absent = [j+1 for j in range(9) if not (58 >> j & 1)]
    a, b, c, d, e = absent
    rows.extend(force(a, b, c)+[(-d, a, b), (-e, a, b)])
    assert [x for x in range(512) if holds(rows, x)] == [58]
    # First four-clause group lifted on trees. All trials see this order
    # of the seven triangle rows, under a signed permutation of the names.
    rng = Random(8541)
    names = [rng.choice([-1, 1])*j for j in range(1, len(edges)+1)]
    rng.shuffle(names)
    signed = [tuple((1 if i > 0 else -1)*names[abs(i)-1] for i in r) for r in rows]
    chosen, rest, count = blocks(signed)
    assert len(chosen) == 2 and len(rest) == 8 and count == 3
    x = read(len(names), signed, Random(485))
    assert x is not None
    local = sum(early.bit(x, k) << j for j, k in enumerate(names))
    assert local == 58
    print("old", len(names), "word", x, "edge labels", local, "rank check",
          inspect(len(names), signed, x), flush=True)
    return len(names), signed, x


def pins(n):
    def ring(q):
        return [(-i, i % n+1, q) for i in range(1, n+1)]

    left = force(n+1, n+2, n+3) + ring(n+1)
    right = force(n+4, n+5, n+6)
    pointwise = right + [(i, n+4, n+5) for i in range(1, n+1)]
    coupled = right + ring(n+4) + [(1, n+4, n+5)]

    def excess(rows):
        return len(span(total(label(j) for j in r) for r in rows)) - (n+6)

    for pin in [pointwise, coupled]:
        assert [x for x in range(1 << (n+3))
                if holds(pin, (x & ((1 << n)-1)) | ((x >> n) << (n+3)))] == [(1 << n)-1]
    assert [x for x in range(1 << (n+3)) if holds(left, x)] == [0, (1 << n)-1]
    print("ports", n, "individual", excess(left+pointwise), "joint", excess(left+coupled))
    assert excess(left+pointwise) == n+2 and excess(left+coupled) == 4


def signed():
    n, clauses, word = orientation_example()
    rng = Random(951)
    masks = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
    guess = address(word, [linear(rows, 31) for rows in masks])
    pad = 1 << (250+26*n).bit_length()
    rows, truth, z, length = source(n, word, [], [], masks, pad)
    start = 8+early.B
    rows.extend(tuple(i+start if i > 0 else i-start for i in c) for c in clauses)
    assert z == guess and length <= pad
    with patch.object(late, "PAD", pad):
        f, true = next(p for seed in range(400, 500)
                       if (p := late.circuit(seed, source=lambda: (rows, truth, z, length))))
    size, body = f.full()
    perm, printed = late.rename(size, body, Random(915))
    del body
    x, y = [late.relabel(w, perm) for w in f.pair(true)]
    assert late.satisfied(printed, x, y)
    loops = [abs(perm[f.tags[i, i]]) for i in range(8)]
    diffs = [late.chord(late.high(late.H, root)) for root in late.X]
    bits = late.packed(x ^ y, loops)
    assert bits == diffs[guess & 7]
    parities = [a for a in range(256) if dot(a, diffs[guess & 7])]

    def score(w):
        return Fraction(sum(dot(a, w) for a in parities), len(parities))

    matched = sum(score(diffs[i & 7]) for i in range(32))/32
    assert matched == Fraction(9, 16) and score(bits) == 1
    print("names", size, "proper ternaries", len(printed), "predicted", guess,
          "real", score(bits), "fresh", matched)


if __name__ == "__main__":
    for q in [3, 5, 9]:
        pins(q)
    assert 58 in fibers()
    assert len(fibers(True)) == 12
    signed()
