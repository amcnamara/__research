"""Conditional four-word-list check after deleting real signed clauses.

The two hidden letters give the polynomial a+bT. Coefficients of its
cube include ab, wired with two definitions. The --print trial checks
the reader at prescribed omissions, separately from the random choice
of a leaf in covering_missing_signs_in_a_common_clause_order.py.
"""
from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from inspecting_the_last_unknown_clauses_on_a_signed_address import (
    admissible, bit, dense, folded, propagator, reduced, signed_pair, tap, unpack)


def karatsuba(x, y, bits):
    if bits == 1:
        return x & y
    t = bits//2
    a, b = x & ((1 << t)-1), x >> t
    c, d = y & ((1 << t)-1), y >> t
    low = karatsuba(a, c, t)
    high = karatsuba(b, d, t)
    mix = karatsuba(a ^ b, c ^ d, t) ^ low ^ high
    return low ^ (mix << t) ^ (high << (2*t))


def powers():
    rows = []
    for x in range(16):
        enc, v = 1, 1
        for i in range(1, 8):
            prev = v
            v = karatsuba(v, x, 32)
            assert v == np.bitwise_xor.reduce([0]+[x << j for j in range(24)
                                                    if prev >> j & 1])
            if i % 2:
                enc |= v << (1+24*(i//2))
        rows.append(enc)
    tested = 0
    for d in range(1, 9):
        for subset in combinations(rows, d):
            acc = 0
            for z in subset:
                acc ^= z
            assert acc
            tested += 1
    print("nonempty odd-power checks through size eight", tested)


def active_cube(q, rng):
    rows, n, x, active = dense(q, rng)
    a, b = 2*q, 2*q+9
    left, right, out = n, n+1, n+2
    pad = 3*q
    for u, v in [(a, left), (b, right)]:
        scope = (1 << u) | (1 << v) | (1 << pad)
        for z, p in product(range(2), repeat=2):
            rows.append((scope, (z << u) | ((1-z) << v) | (p << pad)))
        x |= (x >> u & 1) << v
    first = len(rows)
    for i, j in [(a, b), (left, right)]:
        two = (1 << i) | (1 << j)
        rows.append((two | (1 << out), two))
        for h in [i, j]:
            for z in [0, 1]:
                rows.append(((1 << h) | (1 << out) | (1 << pad),
                             (1 << out) | (z << pad)))
    x |= ((x >> a) & (x >> b) & 1) << out
    assert all(x & s != w for s, w in rows)
    for u, v in product(range(2), repeat=2):
        for erased in range(first, len(rows)):
            values = []
            for guess in [0, 1]:
                t = (u << a) | (v << b) | (u << left) | (v << right) | (guess << out)
                if all(t & s != w for h, (s, w) in enumerate(rows[first:], first)
                       if h != erased):
                    values.append(guess)
            assert values == [u*v]
    assert not any(x >> i & 1 for i in (a, b))
    n += 3
    parts = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
    parts[0][0] = (parts[0][0] & ~6) | 2
    # Keep the same root under variation of uncharged heavy signs.
    # The two cube arguments can produce four distinct roots 0,1,2,3.
    use = [1 << a, 1 << b, 0, 1 << out, 0]
    for j, r in enumerate(folded(parts)):
        subspace = ((1 << q)-1) << (2*q) | (7 << (n-3))
        flip = ((r >> 1) & subspace) ^ use[j]
        parts[j][2] ^= flip << 1
        parts[j][2] ^= bit((r ^ (flip << 1)) & (1+2*x)) ^ int(j == 0)
    for i, j in product(range(2), repeat=2):
        v = x ^ (i << a) ^ (i << left) ^ (j << b) ^ (j << right) ^ (i*j << out)
        assert sum(bit(r & (1+2*v)) << k for k, r in enumerate(folded(parts))) == (
            (i ^ 1) + 2*j + 8*i*j)
    return rows, n, x, parts, active, first


def guard_hash(g, pad):
    return ((abs(g)*2246822519 + pad*3266489917) >> 3) % (1 << 32), int(g > 0)


def guard_pair(n, raw, digest):
    # Hash the possible *pairs*, not individual incidence counts.
    ids = np.sort(abs(raw), axis=1).astype(np.int64)
    v, f = np.unique(np.concatenate([ids[:, i]*(n+1)+ids[:, j]
                                    for i, j in combinations(range(3), 2)]),
                     return_counts=True)
    cand = []
    for key in v[f >= 10]:
        x, y = divmod(int(key), n+1)
        for a, b in [(x, y), (y, x)]:
            g = a if digest[1] else -a
            if guard_hash(g, b) == digest:
                cand.append((g, b))
    assert len(cand) == 1, (len(cand), cand[:8], digest)
    return cand[0]


def pool(name):
    return (name*7611 + 30) % 127 < 64


def predict(name):
    return 1-2*((name*65537 >> 4) & 1)


def read(n, raw, q, digest, joint):
    g, pad = guard_pair(n, raw, digest)
    degree = np.bincount(abs(raw).ravel(), minlength=n+1)
    heavy = np.flatnonzero((degree >= q*q-8) & (degree <= q*q+120))
    assert len(heavy) == 3*q
    implications = raw[(raw == g).any(axis=1) & (abs(raw) == pad).any(axis=1)]
    forced = implications[(implications != g) & (abs(implications) != pad)]
    compact, ctr = reduced(n, raw)
    assert min(ctr[1], ctr[2], ctr[3]) >= 1
    run = propagator(n, compact)
    v = run(np.zeros(n+1, dtype=np.int8), np.r_[-g, forced], True)
    unknown = [int(i) for i in heavy if not v[i]]
    complete = []
    wanted = [i for i in unknown if not joint or pool(i)]
    assert len(wanted) == 2
    assert len(unknown) == 2+joint
    for a, b in product([-1, 1], repeat=2):
        guess = {wanted[0]: a, wanted[1]: b}
        values = run(v.copy(), np.array([i*guess.get(i, predict(i)) for i in unknown]))
        undecided = np.flatnonzero(values[1:] == 0)+1
        assert len(undecided)
        pair = [run(values.copy(), sign*undecided[:1]) for sign in [1, -1]]
        assert all(np.all(x[1:]) for x in pair)
        complete.append(pair)
    return complete

def physical():
    rng = Random(236)
    q = 36
    rows, n, old, parts, active, gate = active_cube(q, rng)
    rename, relabel = tap.rename, tap.relabel
    cache, actual = {}, []

    def erase(size, allrows, random):
        first = len(list(tap.group(9)))
        private = first+len(rows)
        deleted = {0, 2, 4, first, first+active, first+active+9,
                   private+2, private+6, private+10, first+gate}
        perm, raw = rename(size, allrows, random)
        heavy = [perm[9+tap.B+2*q+j] for j in range(q)]
        assert all(pool(abs(heavy[i])) for i in (0, 9)), (heavy[0], heavy[9])
        extra = [first+active+j for j, i in enumerate(heavy)
                 if not pool(abs(i)) and predict(abs(i)) ==
                 (1 if i > 0 else -1)*(2*(old >> (2*q+j) & 1)-1)]
        assert len(extra) >= 1
        target = first+active
        assert abs(allrows[target][0]) == 9+tap.B+3

        def after(skip):
            missing = {tuple(sorted(perm[x] if x > 0 else -perm[-x] for x in allrows[j]))
                       for j in skip}
            out = [r for r in raw if tuple(sorted(r)) not in missing]
            assert len(raw) == len(out)+len(skip)
            return np.array(out, dtype=np.int32)

        cache["data"] = (size, guard_hash(perm[9], abs(perm[1])),
                         after(deleted), after(deleted | {extra[0]}))
        return perm, raw

    def check(v, perm):
        w = relabel(v, perm)
        actual.append(w)
        return w

    original = tap.product_gate

    def avoid(t, i, j, cap):
        if 1 <= i < j <= 6:
            yield (-i, -j, t)
            for z in (i, j):
                yield (-t, z, cap)
                yield (-t, z, -cap)
        else:
            yield from original(t, i, j, cap)

    with patch.object(tap, "product_gate", avoid), patch.object(
            tap, "generator", admissible), patch.object(
            tap, "rename", erase), patch.object(tap, "relabel", check):
        signed_pair(rows, n, old, parts, 1)

    size, digest, alone, joint = cache["data"]
    true = [unpack(w, size) for w in actual]
    previous = None
    for kind, remaining in enumerate([alone, joint]):
        pairs = read(size, remaining, q, digest, kind)
        winners = [j for j, (u, v) in enumerate(pairs)
                   if any(np.array_equal(u, x) and np.array_equal(v, y)
                          for x, y in (true, true[::-1]))]
        assert len(winners) == 1
        changes = [set(np.flatnonzero(u != v)) for u, v in pairs]
        names = sorted(set.union(*changes))
        masks = {sum(1 << j for j, name in enumerate(names) if name in z)
                 for z in changes}
        assert len(masks) == 4 and 0 not in masks
        assert all((a ^ b) not in masks for a, b in combinations(masks, 2))
        if previous is not None:
            assert previous == masks
        previous = masks
        # Push the uniform ambient mask onto the four measured signs.
        # Every value in its image has the same number of preimages.
        outcomes = {0}
        ordered = sorted(masks)
        for j in range(len(names)):
            effect = sum(((d >> j) & 1) << i for i, d in enumerate(ordered))
            outcomes |= {e ^ effect for e in outcomes}
        hits, total = Counter(), 0
        for m in outcomes:
            sign = {d: 1-2*((m >> i) & 1) for i, d in enumerate(ordered)}
            weight = (2-sum(sign.values()))**2
            total += weight
            for d in masks:
                hits[d] += weight*(sign[d] == -1)
        assert all(4*hits[d] == 3*total for d in masks)
        print("joint, retained, completions, support, true list index, mass on cuts",
              bool(kind), len(remaining), len(pairs), len(names), winners[0], "3/4")


if __name__ == "__main__":
    powers()
    if "--print" in argv:
        physical()
