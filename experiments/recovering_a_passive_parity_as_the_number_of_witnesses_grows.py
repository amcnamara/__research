"""A passive parity example from one signed history, with no solution list.

Only convert() is the procedure supplied to a learner. The other routines
check its exact averaging identity, including rank failures, by enumeration.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import numpy as np

from removing_public_hash_rows_from_passive_replies_with_three_witnesses import (
    HashBody, alphabet, combine, decode, parity, parse, public_rows, verify,
)


def kinds(cap):
    return [(k, r, w) for k in range(1, cap+1)
            for r in range(k) for w in range(1+bool(r))]


def factor(columns, m):
    """B=LC. L is ordered independent columns. C depends only on row
    space. C times the all-ones column is zero or the first unit vector.
    """
    basis = [sum((v >> i & 1) << j for j, v in enumerate(columns))
             for i in range(m)]
    frame = []
    for j, column in enumerate(columns):
        r = len(frame)
        pivot = next((i for i in range(r, m) if basis[i] >> j & 1), None)
        if pivot is not None:
            frame.append(column)
            basis[r], basis[pivot] = basis[pivot], basis[r]
            for i in range(m):
                if i != r and basis[i] >> j & 1:
                    basis[i] ^= basis[r]
    basis = basis[:len(frame)]
    odd = next((i for i, row in enumerate(basis) if parity(row)), None)
    if odd is not None:
        for v in basis, frame:
            v[0], v[odd] = v[odd], v[0]
        for i in range(1, len(basis)):
            if parity(basis[i]):
                basis[i] ^= basis[0]
                frame[0] ^= frame[i]
    return tuple(frame), tuple(basis)


def feature(rows, h, z, reply, k, shift, frame, w):
    first = combine(rows, shift)
    aux = tuple(combine(rows, selector) for selector in frame)
    out = h ^ (first & ~1), *(a >> 1 for a in aux)
    flip = (first & 1) ^ ((k+1) & 1) ^ ((aux[0] & 1) if w else 0)
    return out, reply ^ z ^ flip


def convert(blank, trial, reply, kind, bits):
    """Use public prefix pins, one reply and bits(j) giving j fresh bits.
    w selects the right-hand-side sign, never a test on the sampled basis.
    """
    rows, h, z = parse(blank, trial)
    k, r, w = kind
    assert 0 <= r < k and w in (0, 1) and w <= r
    m = len(rows)
    frame, _ = factor(tuple(bits(m) for _ in range(k-1)), m)
    if len(frame) != r:
        return (bits(blank.D), *(bits(blank.names) for _ in range(r))), bits(1)
    return feature(rows, h, z, reply, k, bits(m), frame, w)


def span(columns):
    points = {0}
    for x in columns:
        points |= {j ^ x for j in points}
    return frozenset(points)


def census_frames(m, d):
    """Every basis of each dimension sees every ordered frame exactly
    once. Sum all rank-gated character expectations on every residual
    tuple, including the cases with repeated or zero columns.
    """
    size = 1 << m
    groups = defaultdict(set)
    spaces = {}
    for columns in product(range(size), repeat=d):
        frame, basis = factor(columns, m)
        r = len(frame)
        assert len(span(frame)) == 1 << r
        assert not any(parity(j) for j in basis[1:])
        col = [sum((b >> j & 1) << i for i, b in enumerate(basis)) for j in range(d)]
        assert columns == tuple(combine(frame, mask) for mask in col)
        assert basis == spaces.setdefault(span(basis), basis)
        assert frame not in groups[basis]
        groups[basis].add(frame)
    common = {}
    by_rank = Counter()
    for c, frames in groups.items():
        r = len(c)
        assert frames == common.setdefault(r, frames)
        assert len(frames) == prod(size-(1 << i) for i in range(r))
        by_rank[r] += 1
    # A frame represents a basis of linear forms on the raw rows. Test
    # that every fixed one gives all raw blocks equally often.
    if d == 3:
        for r, frames in common.items():
            for frame in frames:
                counts = Counter(tuple(combine(rows, v) for v in frame)
                                 for rows in product(range(8), repeat=m))
                assert len(counts) == 8**r and set(counts.values()) == {8**(m-r)}
    # Sum over the stream's random frame, keeping its full probability
    # within the rank. Divide by the number of subspaces of that rank.
    answers = {}
    for residual in product(range(size), repeat=d):
        tally = Counter()
        for c in groups:
            r = len(c)
            flat = tuple(combine(residual, b) for b in c)
            subtotal = sum(1-2*(sum(parity(u & v) for u, v in zip(frame, flat)) & 1)
                           for frame in common[r])
            stream = F(subtotal * by_rank[r], size**d)
            tally[r] += stream/by_rank[r]
        assert sum(tally.values()) == (not any(residual))
        answers[residual] = tally
    if d == 3:
        print("width", m, "selectors", [len(common.get(r, ()))*by_rank[r] for r in range(4)])
    return answers


def directions(words, tags):
    for t in range(1, 1 << len(words)):
        k = t.bit_count()
        for u in range(1, 1 << len(words)):
            if u & ~t or not parity(u):
                continue
            others = t ^ (u & -u)
            yield k, u, tuple(i for i in range(len(words)) if others >> i & 1), combine(tags, u)


def sign(j):
    return 1-2*parity(j)


def four(p, words, m, tables):
    """Compare the uncompressed force score with the rank average for
    every physical mask. Multiply by either observed sign on both sides.
    """
    tags = tuple(p.field.tag(x, p.t) for x in words)
    dirs = list(directions(words, tags))
    assert sum(F(k, 1 << (k-1)) for k, *_ in dirs) == 32
    assert all(decode(p, (tag,)) in words for *_, tag in dirs)
    masks = 1 << p.D
    assert masks == 1024
    odd = tuple(u for u in range(16) if parity(u))
    chars = np.array([[sign(h & combine(tags, u)) for h in range(masks)]
                      for u in odd], dtype=np.int64)
    assert np.array_equal(chars @ chars.T, masks*np.eye(8))
    chi = {u: chars[j] for j, u in enumerate(odd)}
    size = 1 << m
    shifts = [F(sum(sign(a & v) for a in range(size)), size) for v in range(size)]
    sets = set()
    observed = Counter()
    joint = [F(0) for _ in range(4)]
    total = 0
    cache = {}
    for rows in product(range(16), repeat=m):
        residues = tuple(sum(parity(a & (2*x+1)) << j for j, a in enumerate(rows))
                         for x in words)
        if residues not in cache:
            live = tuple(i for i in range(4) if not residues[i])
            sets.add(live)
            target = np.zeros(masks, dtype=np.int64)
            if live:
                base = chi[1 << live[0]]
                target = base * np.all([chi[1 << i] == base for i in live], axis=0)
            # Pool the exact rank sums after the first selector shift.
            by_tag = defaultdict(F)
            first = [F(0) for _ in range(4)]
            for k, u, js, _ in dirs:
                term = shifts[combine(residues, u)] * F((-1)**(k+1), 1 << (k-1))
                if term:
                    for r, charge in tables[k-1][tuple(residues[j] for j in js)].items():
                        by_tag[u] += term * charge
                        if u == 1:
                            first[r] += term * charge
            signed = sum(int(by_tag[u]*8)*chi[u] for u in odd)
            assert all((f*8).denominator == 1 for f in by_tag.values())
            assert np.array_equal(signed, target*8)
            cache[residues] = target, first
        target, first = cache[residues]
        total += int(np.count_nonzero(target))
        # At width three test a literal, adversarially chosen reply.
        if m == 3:
            flip = -sign(sum((residues[j+1] & (1 << j)) for j in range(3)))
            for z in (0, 1):
                reply_sign = (-1)**z * flip * chi[1]
                observed[z] += int(np.sum(target*((-1)**z * reply_sign)))
            for r in range(4):
                joint[r] += flip*first[r]
    assert len(sets) == (1 if not m else (16 if words[-1] == 4 else 8 if m == 1 else 12))
    den = 16**m * masks
    print(words, m, "sets", len(sets), "force", F(total, den))
    if m == 3:
        result = [f/16**m for f in joint]
        print("hostile by rank", *result)
        assert F(observed[0], den) == F(observed[1], den) == sum(result)
        if words[-1] == 4:
            assert result == [0, 0, 0, F(1, 32768)]
    return total, den


def lower_rank_control():
    """With zero as first word the primary tag shift never changes its
    sign. Even giving the three row constants away, they just flip the
    trace label by a known sign. Enumerate the remaining raw matrices.
    """
    counts = Counter()
    for rows in product(range(8), repeat=3):
        trace = sum(row & (1 << j) for j, row in enumerate(rows))
        flat = [combine(rows, u) for u in range(8)]
        for u, v in product(range(8), repeat=2):
            counts[u, v, flat[u], flat[v]] += sign(trace)
    assert counts and not any(counts.values())
    print("fair histograms for two raw combinations", len(counts))

def physical(p, words):
    rng = Random(1821)
    blank = HashBody(3, ())
    neg = HashBody(3, alphabet(3))
    totals = Counter()
    kinds4 = kinds(4)
    assert len(kinds4) == 16
    samples = [(a,) for a in range(16)]+[(0, 0), (2, 3), (2, 4), (6, 6),
                                         (2, 4, 8), (3, 4, 9), (7, 7, 7)]
    for rows in samples:
        full = rows+tuple(rng.randrange(16) for _ in range(p.q-1-len(rows)))
        for v, z, h in product((3, 4), (0, 1), (0, 7, 1023)):
            hist = blank.history(len(rows), v, full, h, z)
            active = rows if v == 4 else ()
            for model in (p, neg):
                arms = public_rows(model, None, hist)
                for b in range(2):
                    assert parse(blank, arms[b]) == (active, h, z)
                    for x in words:
                        out = blank.complete(hist, b, [x])
                        got = verify(model, hist, b, arms[b], out)
                        live = all(sign(j & (2*x+1)) == 1 for j in active)
                        assert got == (model is p and live and b == z ^ parity(h & p.field.tag(x, p.t)))
                        totals["checks"] += 1
                        totals["passed"] += got
                    for kind in kinds4:
                        k, r, w = kind
                        trace = []
                        def bits(n):
                            trace.append(rng.getrandbits(n))
                            return trace[-1]
                        out, bit = convert(blank, arms[b], b, kind, bits)
                        assert len(out) == r+1 and bit in (0, 1)
                        frame, _ = factor(trace[:k-1], len(active))
                        if len(frame) != r:
                            assert out == tuple(trace[k-1:-1]) and bit == trace[-1]
                            totals["fair"] += 1
                        else:
                            assert (out, bit) == feature(active, h, z, b, k, trace[-1], frame, w)
                            totals["kept"] += 1
    print("signed", words, dict(totals))


def growing():
    # Eight solutions on six names, from signed pins balanced over the
    # two spectator signs. Independently test each odd tag sum.
    cnf = [(-i, j, k) for i in (4, 5, 6) for j in (1, -1) for k in (2, -2)]
    p = HashBody(6, cnf)
    words = tuple(x for x in range(64) if p.verified(x))
    assert words == tuple(range(8))
    tags = tuple(p.field.tag(x, p.t) for x in words)
    assert len(kinds(len(words))) == 64
    for u in range(256):
        if parity(u):
            tag = combine(tags, u)
            assert p.field.unpack(tag, p.t) == [x for x in words if u >> x & 1]
            assert decode(p, (tag,)) in words
    # No subspace enumeration for large sizes.
    rng = Random(772)
    for d in (7, 31, 63, 127):
        for m in (0, 1, d//2, d, 2*d):
            cols = tuple(rng.getrandbits(m) for _ in range(d))
            frame, basis = factor(cols, m)
            assert not any(parity(row) for row in basis[1:])
            assert cols == tuple(combine(frame, sum((row >> i & 1) << j
                for j, row in enumerate(basis))) for i in range(d))
    print("128 odd sums on eight true words; selector factorization through 127 columns")


if __name__ == "__main__":
    models = {}
    for words in [(0, 1, 2, 3), (0, 1, 2, 4)]:
        cnf = [c for c in alphabet(3)
               if sum((j < 0) << i for i, j in enumerate(c)) not in words]
        p = HashBody(3, cnf)
        assert tuple(x for x in range(8) if p.verified(x)) == words
        models[words] = p
    for m in range(4):
        tables = [census_frames(m, d) for d in range(4)]
        for words, model in models.items():
            four(model, words, m, tables)
    lower_rank_control()
    for words, model in models.items():
        physical(model, words)
    growing()
