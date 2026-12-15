"""Passive conversion for exactly three solutions of the signed public input.

No solution list enters convert() or inject(). The census uses tiny
solutions, as does the check that the output can be decoded.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import numpy as np

from removing_the_seed_from_passive_replies_on_two_satisfying_words import (
    HashBody, alphabet, combine, parity, parse, public_rows, verify,
)


KINDS = ("single", "triple", "odd", "even", "two")
BLOCKS = dict(single=0, triple=0, odd=1, even=1, two=2)


def feature(rows, kind, r, u, v):
    """Return mask shifts, label shift and keep numerator over 4*2^(2m).
    Discarded observations are replaced by fresh fair pairs.
    """
    k = 1 << len(rows)
    a = combine(rows, r)
    extra = ()
    label = a & 1
    if kind == "single":
        weight = (2*k-1)**2
    elif kind == "triple":
        weight = 4
    elif kind in ("odd", "even"):
        b = combine(rows, u)
        extra = (b >> 1,)
        if kind == "odd":
            label ^= (b & 1) ^ 1
            weight = 2*k*(2*k-1)*bool(u)
        else:
            weight = 4*k*bool(u)
    else:
        assert kind == "two"
        b, c = combine(rows, u), combine(rows, v)
        extra = (b >> 1, c >> 1)
        label ^= (b ^ c) & 1
        weight = 4*k*k*bool(u and v and u != v)
    return a & ~1, extra, label, weight


def convert(blank, trial, reply, kind, bits):
    """One passive observation gives one independent sample of this kind."""
    rows, h, z = parse(blank, trial)
    m = len(rows)
    delta, extra, flip, weight = feature(rows, kind, bits(m), bits(m), bits(m))
    if bits(2+2*m) >= weight:
        return (bits(blank.D), *(bits(blank.names) for _ in extra)), bits(1)
    return (h ^ delta, *extra), reply ^ z ^ flip


def inject(blank, u, v, hashes, z, kind, address, label, fair):
    """Converse. Generate a new history from an independent-noise example.
    hashes is a full list of independent uniform rows with constants.
    """
    h, *extra = address
    assert len(extra) == BLOCKS[kind]
    m = u if v >= 4 else 0
    data = list(hashes)
    if m == len(extra):
        for i, g in enumerate(extra):
            data[i] = 2*g+(data[i] & 1)
        flip = 0
        if kind == "odd":
            flip = (data[0] & 1) ^ 1
        elif kind == "two":
            flip = (data[0] ^ data[1]) & 1
        out = label ^ z ^ flip
    else:
        out = fair
    return blank.history(u, v, tuple(data), h, z), out


def decode(p, address):
    """The actual public source can be used to check any proposed word."""
    words = p.field.unpack(address[0], p.t)
    return next((x for x in words or [] if x < 1 << p.names and p.verified(x)), None)


def directions(p, words):
    first = tuple(p.field.tag(x, p.t) for x in words)
    star = first[0] ^ first[1] ^ first[2]
    for i, x in enumerate(words):
        y, z = words[(i+1) % 3], words[(i+2) % 3]
        yield "single", (first[i],), 4
        yield "odd", (first[i], y), 2
        yield "odd", (first[i], z), 2
        yield "even", (first[i], y ^ z), 1
        yield "even", (star, y ^ z), 1
        yield "two", (first[i], y, z), 1
    yield "triple", (star,), 1
    yield "two", (star, words[1], words[2]), 1


def sign(x):
    return 1-2*parity(x)


def forced(rows, words, chars):
    hits = tuple(i for i, x in enumerate(words)
                 if all(parity(row & (2*x+1)) == 0 for row in rows))
    if not hits:
        return hits, np.zeros_like(chars[0])
    good = np.all(
        chars[list(hits)] == chars[hits[0]], axis=0)
    return hits, chars[hits[0]] * good


def census(p, m):
    """All h and both polarities, using the linear character basis to sum
    the fresh selectors first. The census never predicts a second reply.
    """
    full = 1 << p.D
    mask = np.arange(full, dtype=np.int64)
    par = np.array([parity(i) for i in mask])
    words = (1, 2, 4)
    dirs = list(directions(p, words))
    assert sum(weight for kind, a, weight in dirs) == 35
    tags = [p.field.tag(x, p.t) for x in words]
    tags.append(tags[0] ^ tags[1] ^ tags[2])
    assert all(decode(p, a) in words for _, a, _ in dirs)
    chars = np.array([1-2*par[mask & tag] for tag in tags])
    k = 1 << m
    output = {kind: Counter() for kind in KINDS}
    weak = Counter()
    classes, reverse = Counter(), Counter()
    numerator = joint = 0
    for rows in product(range(16), repeat=m):
        live, target = forced(rows, words, chars)
        classes[live] += 1
        tally = [0]*4
        # At width two use a hostile label equal to the first
        # character times residuals of the other two names.
        if m == 2:
            hard = sign((rows[0] & 5) ^ (rows[1] & 9))
            numerator += int(np.sum(target * hard * chars[0]))
        for r, u, v in product(range(k), repeat=3):
            features = {kind: feature(rows, kind, r, u, v) for kind in KINDS}
            for kind, (_, extra, _, weight) in features.items():
                if weight:
                    output[kind][extra] += weight
            for kind, (t, *w), weight in dirs:
                delta, extra, flip, mul = features[kind]
                phase = sign(delta & t)*(1-2*flip)
                for a, g in zip(w, extra):
                    phase *= sign(a & g)
                tally[tags.index(t)] += weight * mul * phase
                if m == 2 and kind == "two" and t == tags[0]:
                    joint += hard * phase * bool(mul)
            if m == 2:
                # Test any fixed mask shift and any single auxiliary
                # row, even retaining the entire vector of constants.
                delta = features["single"][0]
                constants = tuple(row & 1 for row in rows)
                weak[r, u, constants, combine(rows, u) >> 1] += hard*sign(delta & tags[0])
        linear = np.array(tally) @ chars
        for z in (0, 1):
            reply = par[(mask*37+sum(rows)+z) % full]
            observed = 1-2*(reply ^ z)
            assert np.array_equal(observed*linear, observed*target*(16*k**5))
            for kind, (tag, *w), _ in dirs:
                if BLOCKS[kind] != m:
                    continue
                b = par[mask & tag]
                for row, name in zip(rows, w):
                    b = b ^ parity((row >> 1) & name)
                # The reverse map works on arrays of all masks as well.
                h = rows+(0,)*(p.q-1-m)
                _, result = inject(p, m, 4, h, z, kind,
                                   (0, *(row >> 1 for row in rows)), b, 0)
                reverse[kind, tag, *w] += int(np.sum(target*(1-2*(result ^ z))))
    for kind, hist in output.items():
        assert not hist or (len(hist) == 8**BLOCKS[kind] and len(set(hist.values())) == 1)
        assert bool(hist) == (m >= BLOCKS[kind])
    den = 16**m * full
    assert len(classes) == (1 if not m else 8)
    assert reverse
    for (kind, *_), weight in reverse.items():
        assert F(weight, 2*den) == dict(single=F(1, 4), triple=F(1, 4),
            odd=F(3, 32), even=F(1, 32), two=F(1, 256))[kind]
    if m == 2:
        assert not any(weak.values()) and len(weak) == 400
        assert F(numerator, den) == F(joint, 4*16**m*k**3) == F(1, 256)
        print(f"silent histograms={len(weak)} joint={F(numerator, den)} "
              f"two-block={F(joint, 16**m*k**3)}")
    if not m:
        # At width zero the triple tag can be the only useful coefficient.
        assert int(chars[3] @ target) == full//4
        assert all(int(c @ chars[3]) == 0 for c in chars[:3])
    print(f"width {m}, {len(classes)} sets, {2*den*k**3} shifts, {len(reverse)} reverse directions")
    return 2*den*k**3


def physical(p):
    blank = HashBody(3, ())
    neg = HashBody(3, alphabet(3))
    rng = Random(1812)
    words = (1, 2, 4)
    counts = Counter()
    seen = set()
    rngbits = rng.getrandbits
    for rows in [(a,) for a in range(16)] + [(2, 2), (3, 2), (2, 4), (6, 8)]:
        full = rows+tuple(rng.randrange(16) for _ in range(p.q-1-len(rows)))
        for v, z, h in product((3, 4), (0, 1), (0, 1, 7, 1023)):
            y = blank.history(len(rows), v, full, h, z)
            live = tuple(x for x in words if v == 3 or all(sign(row & (2*x+1)) == 1 for row in rows))
            seen.add(live)
            for model in (p, neg):
                arms = public_rows(model, None, y)
                for x, b in product(words, range(2)):
                    result = verify(model, y, b, arms[b], blank.complete(y, b, [x]))
                    assert result == (model is p and x in live and b == z ^ parity(h & p.field.tag(x, p.t)))
                    counts["tested"] += 1
                    counts["verified"] += result
                for kind, b in product(KINDS, range(2)):
                    vector, bit = convert(blank, arms[b], b, kind, rngbits)
                    assert len(vector) == 1+BLOCKS[kind] and bit in (0, 1)
                    counts["converted"] += 1
    assert len(seen) == 8
    for kind, target, _ in directions(p, words):
        m = BLOCKS[kind]
        for xx, yy in product([0, 1], repeat=2):
            hs = tuple(rng.randrange(16) for i in range(p.q-1))
            address = (rng.randrange(1024), *(rng.randrange(8) for i in range(m)))
            bit = sum(parity(a & x) for a, x in zip(address, target)) % 2
            history, b = inject(blank, m, 4, hs, xx, kind, address, bit ^ yy, 0)
            trial = public_rows(p, None, history)
            active = tuple(2*g+(row & 1) for g, row in zip(address[1:], hs))
            assert parse(blank, trial[b]) == (active, address[0], xx)
            for x in words:
                val = verify(p, history, b, trial[b], blank.complete(history, b, [x]))
                assert val == (all(sign(a & (2*x+1)) == 1 for a in active)
                               and b == xx ^ parity(address[0] & p.field.tag(x, p.t)))
                counts["reverse"] += 1
    print(f"physical {dict(counts)}")


def supports(p):
    checked = 0
    for triple in combinations(range(8), 3):
        tags = [p.field.tag(x, p.t) for x in triple]
        assert p.field.unpack(tags[0] ^ tags[1] ^ tags[2], p.t) == list(triple)
        checked += 1
    assert decode(p, (0,)) is None
    print(f"odd supports {checked=}")


if __name__ == "__main__":
    model = HashBody(3, [c for c in alphabet(3) if c not in ((-1, 2, 3), (1, -2, 3), (1, 2, -3))])
    assert [i for i in range(8) if model.verified(i)] == [1, 2, 4]
    print("total", sum(census(model, m) for m in (0, 1, 2)))
    supports(model)
    physical(model)
