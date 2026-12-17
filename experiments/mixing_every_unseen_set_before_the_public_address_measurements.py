"""A rank test on conditionally exposed signs and a physical feedback control.

The small layout has a special linear map with full projection after any
one raw read. The proof uses a different construction at growing sizes.
--print checks both signed words under the same public affine challenge.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

import checking_eight_equal_gains_on_the_signed_public_diagonal as late
from calibrating_the_parity_on_all_balanced_public_masks import calibrated
from inspecting_the_last_unknown_clauses_on_a_signed_address import (
    bit, dense, folded, signed_pair, tap)


def powers(a, b):
    # alpha^4 = alpha + 1. Squaring corresponds to
    # (x0+x2, x2, x1+x3, x3).
    sq = 0
    for i, image in enumerate([1, 4, 3, 12]):
        if a >> i & 1:
            sq ^= image
    return (b & 1) | (bit(a & b) << 1) | (bit(sq & b) << 2)


def mix(x):
    seed = (x & 65535) ^ ((x >> 16)*65535)
    a, b, c, d = [(seed >> j) & 15 for j in [0, 4, 8, 12]]
    return powers(a, b), powers(c, d)


def tensor(u, v):
    return sum((v << (3*i)) for i in range(3) if u >> i & 1)


def rank(m):
    rows = [(m >> (3*i)) & 7 for i in range(3)]
    span = {0}
    for a in rows:
        span |= {x ^ a for x in span}
    return len(span).bit_length()-1


def bucket_test():
    # Compress 20 columns into two rows of length five and two of four.
    # Reject a draw when some nonempty sum of at most four vanishes.
    rng = Random(44)
    q = 20
    for trial in range(400):
        a = [(1 << rng.randrange(5)) | (32 << rng.randrange(5))
             | (1024 << rng.randrange(4)) | (16384 << rng.randrange(4)) for _ in range(q)]
        pairs = {x ^ y for x, y in combinations(a, 2)}
        if 0 not in pairs and len(pairs) == 190:
            break
    else:
        raise AssertionError
    # A second random binary projection to 17 bits is enough on this draw.
    for attempt in range(500):
        r = [rng.randrange(1 << 18) for _ in range(17)]
        cols = [sum(bit(x & m) << i for i, m in enumerate(r)) for x in a]
        small = [0] + cols + [x ^ y for x, y in combinations(cols, 2)]
        if len(set(small)) == len(small):
            break
    else:
        raise AssertionError
    count = 0
    for t in combinations(cols, 4):
        sums = {0}
        for x in t:
            sums |= {z ^ x for z in sums}
        assert len(sums) == 16
        count += 1
    print("bucket, projection draws, four-column restrictions",
          trial+1, attempt+1, count)


def transform(v):
    w = v.copy()
    n = 1
    while n < len(w):
        a = w.reshape((-1, 2*n))
        x, y = a[:, :n].copy(), a[:, n:].copy()
        a[:, :n] = x+y
        a[:, n:] = x-y
        n *= 2
    return w


def moments():
    # Every fixed raw bit and either value gives exactly uniform seeds.
    w = np.arange(1 << 17)
    seed = (w & 65535) ^ ((w >> 16)*65535)
    for j in range(17):
        for b in range(2):
            assert np.all(np.bincount(seed[(w >> j & 1) == b]) == 1)
    u = np.array([powers(a, b) for a, b in product(range(16), repeat=2)])
    biases = transform(np.bincount(u))
    assert max(abs(biases[1:])) == 32
    mult = np.array([tensor(int(x), int(y)) for x, y in product(u, repeat=2)])
    count = np.bincount(mult, minlength=512)
    g = transform(count)
    rows = np.array(list(map(rank, range(512))))
    for r in range(1, 4):
        assert (abs(g[rows == r]) <= 65536*(2.0**-r+0.25)).all()
    print("uniform seeds on 34 restrictions, bias by rank",
          [F(int(max(abs(g[rows == r]))), 65536) for r in range(4)])
    # Weighted full response table. A joint history can mask the phase
    # on a subset of the mixed values, even when each generator is fair.
    base = np.arange(512)
    phi = 1-2*((base & 1)*((base >> 1) & 1))
    cell = ((base & 5) != 5).astype(np.int64)
    delta = int(count @ cell)
    weighted = transform(count*phi*cell)
    z = transform(count*cell)
    thresh, coherence = F(5, 8), F(127, 512)
    for scores in [weighted, z]:
        high = np.flatnonzero(abs(scores)*8 >= 5*delta)
        picked = []
        for f in high:
            if all(rank(int(f ^ x0)) >= 3 for x0 in picked):
                picked.append(f)
        assert len(high) and all(any(rank(int(f ^ x0)) < 3 for x0 in picked) for f in high)
        rate = thresh**2*F(delta, 65536)
        assert rate > coherence
        assert len(picked)*(rate-coherence) <= 1-coherence
        print("heavy labels, separated cover, exact list cap", len(high),
              len(picked), (1-coherence)/(rate-coherence))
    # All ordered pairs of measured product rows. For the value of
    # alpha=(1,1), the product coefficient is their XOR.
    x, y = np.indices((512, 512))
    strong = abs(z)*8 >= 5*delta
    dimension_two = strong[x].astype(int)+strong[y]+strong[x ^ y] >= 2
    for i, j in combinations((x, y, x ^ y), 2):
        assert np.sum(strong[i] & strong[j]) == len(high)**2

    def address_law(keep_x, keep_y, keep_both):
        return np.stack([delta+a*z[x]*keep_x+b*z[y]*keep_y+a*b*z[x ^ y]*keep_both
                         for a, b in product((1, -1), repeat=2)])

    out = address_law(1, 1, 1)
    assert out.min() >= 0 and not (out % 4).any()
    # Keep the full span. If two independent characters are heavy,
    # retaining only the individually heavy ones can produce a negative cell.
    raw = address_law(strong[x], strong[y], strong[x ^ y])
    repaired = np.where(dimension_two, out, raw)
    assert raw.min() < 0 and repaired.min() >= 0
    assert (repaired.sum(axis=0) == 4*delta).all()
    # Check the direct probability average on each coset of the annihilator.
    expected = np.full_like(out, delta)
    for idx, row in [(x, 1), (y, 2), (x ^ y, 3)]:
        other = np.arange(4) ^ row
        # x orders the most significant digit here.
        expected = np.where(strong[idx], (out+out[other])//2, expected)
    assert np.array_equal(np.where(dimension_two, out, expected), repaired)
    print("history mass, rank-two pairs, negative cells before, after",
          F(delta, 65536), int(dimension_two.sum()), int((raw < 0).sum()),
          int((repaired < 0).sum()))

def lift(gen):
    q = 17
    old, n, word, active = dense(q, gen)
    gates = []
    answer = word

    def wire(i, j, op):
        nonlocal n, answer
        assert i != j and max(i, j) < n
        slot = n
        n += 1
        gates.append((i, j, slot, op))
        answer |= op(answer >> i & 1, answer >> j & 1) << slot
        scope = (1 << i) | (1 << j) | (1 << slot)
        for x, y in product((0, 1), repeat=2):
            bad = (x << i) | (y << j) | ((1 ^ op(x, y)) << slot)
            old.append((scope, bad))
        return slot

    def add(x, y):
        return wire(x, y, int.__xor__)

    def mul(x, y):
        return wire(x, y, int.__and__)

    def dot(x, y):
        p, r, s, t = [mul(i, j) for i, j in zip(x, y, strict=True)]
        return add(add(p, r), add(s, t))

    def power_bits(s):
        a, b = s[:4], s[4:]
        a2 = [add(a[0], a[2]), a[2], add(a[1], a[3]), a[3]]
        return [b[0], dot(a, b), dot(a2, b)]

    s = [add(i+2*q, 3*q-1) for i in range(16)]
    left, right = power_bits(s[:8]), power_bits(s[8:])
    start = n
    for i, j in product(left, right):
        mul(i, j)
    assert all(answer & d != f for d, f in old)
    assert answer >> start == tensor(*mix(word >> (2*q) & ((1 << q)-1)))

    def store(formula, r):
        # The old side gets one linear request. It reads the active cell
        # for each selector bit and evaluates its own deterministic rows.
        t = (1 << 3) | (1 << (2*q-2))
        for j in range(q):
            mask, bad = formula[active+j]
            assert mask == t | (1 << (2*q+j))
        v = t | sum((1 ^ (formula[active+j][1] >> (2*q+j))) << (2*q+j)
                    for j in range(q))
        for a, b, c, op in gates:
            v |= op(v >> a & 1, v >> b & 1) << c
        return bit(v & r)

    return n, old, answer, start, store


def prefix(tag):
    labels = [late.chord(late.high(late.H, x)) for x in late.X]
    law = calibrated([1 << j for j in range(8)], labels[tag::2], 1)
    assert law is not None
    mass, overflow = law.cdf[-1], (1 << law.width)-law.cdf[-1]
    weights = [r-l for r, l in zip(law.cdf, [0]+law.cdf[:-1], strict=True)]
    gain = []
    for delta in labels:
        hits = sum(w for a, w in enumerate(weights) if bit(a & delta))
        gain.append((hits+F(overflow, 2))/(mass+overflow))
    assert min(gain[tag::2]) == max(gain[tag::2]) > F(1, 2)
    assert min(gain[tag::2]) > sum(gain)/len(gain)
    print("prefix, accepted including fallback, same law fresh",
          tag, gain[tag], sum(gain)/len(gain))
    return law, labels


def true_test():
    rng = Random(601)
    n, old, x, start, store = lift(rng)
    parts = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
    for j, r in enumerate(folded(parts)):
        parts[j][0] ^= bit((1+2*x) & r) ^ int(j == 0)
    root = folded(parts)[0]
    result = []
    for matrix in range(512):
        r = root ^ (matrix << (start+1))
        result.append((r & 1) ^ store(old, r >> 1))
        assert result[-1] == bit((1+2*x) & r)
    assert sum(result) == 256
    prefix(0)
    tag = result[0]
    assert tag == 1
    law, labels = prefix(tag)
    print("request bits, clauses, matches using actual vs frozen answer",
          n, len(old), len(result), result.count(tag))
    if "--print" not in argv:
        return
    verify_reduced_one(old, n, x, parts, law, labels)


def verify_reduced_one(old, n, x, parts, law, labels):
    """Run the complete reduced signed print at measured address one."""
    tag = 1
    assert sum(bit(r & (1+2*x)) << i for i, r in enumerate(folded(parts))) == tag
    seen, observed = {}, []
    relabel = tap.relabel

    def compile_late(_h, seed):
        # Identical high positions at every suffix in this finite test.
        with patch.object(late, "PAD", tap.PAD):
            printer, truth = late.circuit(400, source=tap.make_source)
        for i, y in product(range(8), range(4)):
            assert printer.direct(printer.raw(tap.X[i] | (y << 6)),
                                  positions=True) == late.high(late.H, tap.X[i])
        seen["sites"] = [printer.tags[j, j] for j in range(8)]
        return printer, truth, {w: [labels[i]]*4 for i, w in enumerate(tap.X)}

    def record(w, perm):
        v = relabel(w, perm)
        observed.append(tap.packed(v, [abs(perm[j]) for j in seen["sites"]]))
        return v

    with patch.object(tap, "generator", lambda: late.H), patch.object(
            tap, "build", compile_late), patch.object(tap, "relabel", record):
        signed_pair(old, n, x, parts, 1)
    assert observed[0] ^ observed[1] == labels[tag]
    hits = 0
    for i, hi in enumerate(law.cdf):
        lo = law.cdf[i-1] if i else 0
        if lo < hi:
            assert law.draw(lambda _: lo) == law.draw(lambda _: hi-1) == i
            if bit(observed[0] & i) != bit(observed[1] & i):
                hits += hi-lo
    assert 2*hits > law.cdf[-1]
    print("actual signed mask intervals, hits and total", len(law.cdf), hits, law.cdf[-1])


if __name__ == "__main__":
    bucket_test()
    moments()
    true_test()
