"""Pilot on sparse signed public rows and their uniform history distribution."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import numpy as np

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_pair_of_signed_demand_matrices_for_every_formula_size import alphabet
from passive_histories_on_a_public_noise_verifier import (
    HashBody, affine_body, affine_response, example, parity, passive, read_source,
    training_body,
)


def eligible(rows, x):
    return all(any(((x >> (abs(a)-1)) & 1) ^ (a < 0) for a in c) for c in rows)


def small_degree():
    tags = []
    view = HashBody(4, [])
    for x in range(16):
        equations = []
        for skip in range(4):
            group = tuple(i+1 for i in range(4) if i != skip)
            equations.append((group, parity((15 ^ (1 << skip)) & x)))
        p = affine_body(4, equations)
        tags.append(p.field.tag(x, p.t))
        for z in (0, 1):
            history = p.history(0, 4, [0]*7, (1 << p.D)-1, z)
            arms = public_rows(p, None, history)
            # The reader's layout has no source rows supplied.
            u, bit, word = affine_response(view, arms)
            assert u == x and verify(p, history, bit, arms[bit], word)
    for i in range(16):
        pivot = tags[i] & -tags[i]
        assert pivot
        for j in range(i+1, 16):
            if tags[j] & pivot:
                tags[j] ^= tags[i]
    a = 1-2*((np.arange(65536)[:, None] >> np.arange(16)) & 1)
    for d in [1, 2, 4, 8]:
        b = a.reshape(-1, 2, d)
        x, y = b[:, 0].copy(), b[:, 1].copy()
        b[:, 0], b[:, 1] = x+y, x-y
    cap = int(np.abs(a).max(axis=1).sum())
    assert cap == 546560
    print("affine read", p.n, len(p.base), "mask bits", p.D,
          "correlation", Fraction(cap, 65536*16))


def wide():
    rng = Random(881)
    n = 6
    p = affine_body(n, [((1, 2, 3), 1), ((4, 5, 6), 0)])
    view = HashBody(n, [])
    counts = Counter()
    for _ in range(32):
        A = [rng.getrandbits(n+1) for _ in range(p.q-1)]
        m = rng.randrange(p.q)
        mask = rng.getrandbits(p.D)
        pool = [x for x in range(1 << n) if p.verified(x) and
                all(parity(row & (2*x+1)) == 0 for row in A[:m])]
        for z in (0, 1):
            history = p.history(m, 4, A, mask, z)
            arms = public_rows(p, None, history)
            allowed = {z ^ parity(mask & p.field.tag(x, p.t)) for x in pool}
            counts[tuple(sorted(allowed))] += 1
            result = affine_response(view, arms)
            if not allowed:
                assert result is None
            else:
                x, b, word = result
                assert b in allowed and x in pool and verify(p, history, b, arms[b], word)
    assert len(counts) == 4
    print("16 solutions", p.n, len(p.base), counts)


def apply(A, x):
    return sum(parity(a & x) << i for i, a in enumerate(A))


def errors():
    # Translation by a true secret only permutes the candidates.
    report = Counter()
    examples = {}
    for A in product(range(4), repeat=6):
        offsets = [apply(A, y) for y in range(4)]
        for e in range(64):
            hits = sum((e ^ b).bit_count() <= 2 for b in offsets)
            ok = e.bit_count() <= 2
            report[hits, ok] += 3**(6-e.bit_count())
            examples.setdefault((hits, ok), (A, e))
    assert sum(report.values()) == 4**12
    print("training visits", sorted(report.items()))
    return examples


def test_public(examples):
    rng = Random(319)
    view = HashBody(8, [])
    visited = Counter()
    for case, (A, e) in sorted(examples.items()):
        # The constructor's choices are withheld from the reader.
        y = rng.randrange(4)
        labels = e ^ apply(A, y)
        p = training_body(A, labels)
        x = y | (e << 2)
        tag = p.field.tag(x, p.t)
        for i in range(2):
            mask = rng.getrandbits(p.D)
            noise = rng.randrange(4) == 0
            coded = parity(tag & mask) ^ noise
            history, bit = passive(p, mask, coded, rng)
            assert example(view, history, bit) == (mask, coded)
            arms = public_rows(p, None, history)
            assert arms[0][p.mark:] == arms[1][p.mark:]
            rows = read_source(view, arms[0])
            actual = [u for u in range(256) if eligible(rows, u)]
            expected = sorted(u | ((labels ^ apply(A, u)) << 2) for u in range(4)
                              if (labels ^ apply(A, u)).bit_count() <= 2)
            assert actual == expected and (len(actual), x in actual) == case
            # A dead history can occur even for a uniquely solved source.
            a = sum(history[j] << j for j in range(4))
            if sum(history[j+4] << j for j in range(4)) < 4:
                a = 0
            survives = all(parity((1+2*x) & sum(history[8+9*j+k] << k for k in range(9))) == 0
                           for j in range(a)) and x in actual
            for b in (0, 1):
                w = view.complete(history, b, [x])
                assert verify(p, history, b, arms[b], w) == (survives and b == bit ^ noise)
                visited[survives, b] += 1
    # One wrong auxiliary omission flips a forced answer on this honest instance.
    A = (1, 2, 3)*2
    p = training_body(A, 1)
    assert [u for u in range(256) if p.verified(u)] == [4]
    for z in (0, 1):
        h = p.history(0, 4, [0]*15, 1 << 3, z)
        arms = public_rows(p, None, h)
        for b in (0, 1):
            assert verify(p, h, b, arms[b], view.complete(h, b, [4])) == (b != z)
            assert not verify(p, h, b, arms[b], view.complete(h, b, [0]))
    print("training public", view.n, view.D, "missed the first residual", visited)


def three():
    p = HashBody(3, [c for i, c in enumerate(alphabet(3)) if i not in (1, 2, 4)])
    nom = p.field.tag(1, p.t)
    Y = {x: p.field.tag(x, p.t) for x in (1, 2, 4)}
    f = score = Fraction()
    for take in range(8):
        wt = Fraction()
        for u in range(p.q):
            for v in range(p.q):
                a = Fraction(1, 1 << (0 if v < 4 else u))
                wt += a**take.bit_count()*(1-a)**(3-take.bit_count())/p.q**2
        forced = net = 0
        for mask in range(1 << p.D):
            for z in (0, 1):
                bits = {parity(y & mask) ^ z for x, y in Y.items() if x & take}
                if len(bits) == 1:
                    forced += 1
                    net += 1 if (parity(nom & mask) ^ z) in bits else -1
                if mask == 715:
                    h = p.history(1, 4, [(take ^ 7) << 1]+[0]*6, mask, z)
                    arms = public_rows(p, None, h)
                    assert {b for b in (0, 1) for x in Y if
                            verify(p, h, b, arms[b], p.complete(h, b, [x]))} == bits
        f += wt*forced/2048
        score += wt*net/2048
    assert f == Fraction(33358591, 134217728)
    assert score == (Fraction(2947035+1198245, 3)+Fraction(19173961, 4))/33554432
    print("three forced", f, "fixed tag at 1/4 noise", score/(2*f))


if __name__ == "__main__":
    small_degree()
    wide()
    three()
    test_public(errors())
