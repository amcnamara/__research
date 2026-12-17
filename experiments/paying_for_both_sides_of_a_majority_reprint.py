"""A joint query can depend on every pin even with the replies fixed.

For the four-block check compare the same fake tape at two coefficients.
The optional literal check uses the three-pin signed majority generator.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from measuring_a_majority_twice_on_the_signed_address import (
    A, RAW, OLD, address, bit, change_bits, circuit, instance, majority,
    make_source, parity, readings, relabel, rename, satisfied, sign,
)

Y, P = range(1 << 12), range(16)
FAKE = tuple(product(range(2), repeat=2))


def path(q, a, b):
    return (q, a) if q else (q, a, b)


def query(y, p):
    return ((y >> (3 if p & 4 else 0)) ^ p) & 1


def old(m, q):
    return (m >> q) & 1, (m >> 1) & 1


def answer(y, p, history):
    z = history[1] & (p >> history[0])
    if not history[0]:
        z ^= history[2] & (p >> 1)
    return (z ^ (y >> 6 & p >> 2) ^ (y >> 9 & p >> 3)) & 1


def four():
    # Every fresh p enters all four independent majority selectors.
    # At fixed fake tape both the first query and the terminal sign
    # are affine in y. The second reply is requested only on branch 0.
    pairs, surviving, paired = Counter(), Counter(), Counter()
    energy = wrong = sqprice = total = 0
    for y in Y:
        m = sum(majority((y >> (3*i)) & 7) << i for i in range(4))
        a = [path(q, *old(m, q)) for q in range(2)]
        price = sum(2**(len(t)-1) for t in a)
        assert price == 6
        sqprice += price
        g = Counter()
        for p in P:
            q = query(y, p)
            for t in {path(q, *t) for t in FAKE}:
                g[t] += sign(parity(m & p) ^ answer(y, p, t))
        total += sum(g[t] for t in a)
        energy += sum(F(v*v, 2**(len(t)-1)) for t, v in g.items())
        wrong += sum(F(v*v, 4**(len(t)-1)) for t, v in g.items())
        for j, tape in enumerate(FAKE):
            h = [path(query(y, p), *tape) for p in P]
            u = [sign(parity(m & p) ^ answer(y, p, h[p])) for p in P]
            for p in P:
                for r in P:
                    if h[p] == h[r]:
                        pairs[j, p, r] += u[p] * u[r]
                        surviving[j, p, r] += 1
                    # Binary fingerprint of the requests, using both
                    # linear characters of the request alphabet.
                    paired[j, p, r] += u[p] * u[r] * (
                        1 + sign(h[p][0] ^ h[r][0]))
    for j, p, r in product(range(4), P, P):
        z = pairs[j, p, r]
        assert 2*z == paired[j, p, r]
        assert abs(z) * 2**((p ^ r).bit_count()) <= len(Y)
    assert sum(pairs.values()) == len(FAKE) * energy
    assert total * total <= sqprice * energy
    assert sum(surviving.values()) == len(Y) * len(P)**2 * 2
    assert any(0 < n < len(Y) for n in surviving.values())
    scale = len(Y) * len(P)**2
    assert F(energy, scale) <= F(3, 4)**4 and wrong < energy
    print('four blocks: signed mean, same tape, independent tapes, prices',
          F(total, len(Y)*len(P)), F(energy, scale), F(wrong, scale),
          sqprice // len(Y), Counter(surviving.values()), flush=True)


def bent():
    # Send b of R bits, then one more pairwise quadratic sign.
    # Only test the signed correlation of one aggregate.
    for n in range(2, 11, 2):
        def phase(x):
            return parity(x & (x >> 1) & 341)
        values = [phase(x) for x in range(1 << n)]
        for p, s in enumerate(values):
            swap = ((p & 341) << 1) | ((p >> 1) & 341)
            total = sum(sign(parity(p & x) ^ t ^ values[swap])
                        for x, t in enumerate(values))
            assert values[swap] == s and total == 1 << (n//2)
    print('one extra reply: 2^(-n/2) through n = 10', flush=True)


def tap(y, p):
    # The low bit selects the request. Both majority coefficients
    # are withheld on the old side.
    q = (y ^ p) & 1
    r = (y >> 1) & 1 if q else majority(y)
    return RAW if r else A+(p & 1)


def two_shares(y, p):
    # Vary the same column in the second private coefficient as well.
    source, w0, z0, end = instance(y, p & 1)
    if p < 2:
        return source, w0, z0, end
    old = y | majority(y) << 3
    fixed = make_source(old, first_row_delta=(p & 1) << 4)[0]
    second, w, z, end2 = make_source(
        old, first_row_delta=(p & 1) << 4, second_row_delta=16)
    assert z == address(y, parity(p)) and end == end2
    # The majority gate replaced four pin clauses by six clauses.
    for i, (c, d) in enumerate(zip(fixed, second, strict=True)):
        if c != d:
            assert source[i+2] == c
            source[i+2] = d
    assert satisfied(source, w, w)
    return source, w, z, end


def literal():
    f, _ = circuit(400, source=lambda: instance(0, 0))
    n, rows = f.full()
    col, signed = rename(n, rows, Random(847))
    del rows
    assert (n, len(signed)) == (1110940, 4614869)
    variants = {(y, p): two_shares(y, p) for y, p in product(OLD, range(4))}
    base = variants[0, 0][0]
    edits = sorted({i for rows, *_ in variants.values()
                    for i, c in enumerate(rows) if base[i] != c})
    assert len(edits) == 20

    def label(x):
        return col[x] if x > 0 else -col[-x]

    keys = {frozenset(map(label, base[j])): j for j in edits}
    sites = {abs(x) for k in keys for x in k}
    slots = {}
    for i, c in enumerate(signed):
        if abs(c[0]) in sites:
            j = keys.get(frozenset(c))
            if j is not None:
                assert j not in slots
                row = tuple(map(label, base[j]))
                slots[j] = (i, tuple(row.index(x) for x in c))
    assert set(slots) == set(edits)
    # In this fixed template read the two public inputs from disjoint
    # sets of positions. No satisfying word enters the request or reply.
    def encoded(rows, j):
        return tuple(label(rows[j][i]) for i in slots[j][1])
    gate = {j for j in edits if base[j] != variants[0, 3][0][j]}
    pins = set(edits) - gate
    assert len(gate) == 8 and len(pins) == 12

    def table(part, t):
        out = {tuple(encoded(rows, j) for j in sorted(part)): key[t]
               for key, (rows, *_) in variants.items()}
        assert len(out) == (4 if t else 8)
        return out
    old_table, fresh_table = table(pins, 0), table(gate, 1)
    changes = [change_bits(f, z) for z in range(32)]
    loops = [col[f.tags[i, i]] for i in range(8)]
    totals = Counter()
    choices = Counter()
    for key, (rows, w, z, _) in variants.items():
        for j, (i, _) in slots.items():
            signed[i] = encoded(rows, j)
        def read(part):
            return tuple(signed[slots[j][0]] for j in sorted(part))
        y, p = old_table[read(pins)], fresh_table[read(gate)]
        assert (y, p) == key
        j = tap(y, p)
        choices[col[j]] += 1
        x0, x1 = (relabel(v, col) for v in f.pair(w))
        assert satisfied(signed, x0, x1)
        def cut(v):
            diag = sum(bit(v, t) << i for i, t in enumerate(loops))
            return parity(22 & diag) ^ (bit(v, col[j]) & bit(v, loops[2]))
        def score(z0):
            v = readings(y, p & 1, z0)[j]
            assert changes[z0] & 4
            return sign(parity(22 & changes[z0]) ^ v)
        s = score(z)
        assert s == sign(cut(x0) ^ cut(x1))
        assert bit(x0, col[j]) == bit(x1, col[j]) == readings(y, p & 1, z)[j]
        t = score(z ^ 1)
        totals['actual'] += s
        totals['matched'] += F(s+t, 2)
        totals['keep_first'] += s if j == RAW else F(s+t, 2)
        # Reprint from base coefficient b shifted by a*u. Use g in
        # place of u*M and keep the *same* selected cut.
        for a, u in product(range(2), repeat=2):
            # Choose the second share if correction sees the first.
            # Thus the actual tapped value is the same on the base.
            which = int(j == RAW)
            b = p ^ ((a & u) << which)
            c = address(y, parity(b))
            assert readings(y, b & 1, c)[j] == readings(y, p & 1, z)[j]
            left = sign(u & majority(y)) * (score(c) - score(c ^ a))
            assert left == s - score(z ^ a)
            totals[which] += F(left, 4)
    means = {k:F(v, 32) for k, v in totals.items()}
    print('physical: sites, choices, means', n, len(signed), choices, means, flush=True)
    assert means == {'actual':F(1, 8), 'matched':0, 'keep_first':F(-1, 16),
                     0:F(3, 16), 1:F(-1, 16)}


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--literal', action='store_true')
    four()
    bent()
    if parser.parse_args().literal:
        literal()
