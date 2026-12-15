"""Reverse one noisy mixed parity sample into the original signed history.

The witness lists occur only in tests. A parity direction forwarded by
convert() has zero constant column after the first tag shift. inject()
also accepts the previous, mixed right-side convention.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random

import numpy as np

from recovering_a_passive_parity_as_the_number_of_witnesses_grows import (
    HashBody, alphabet, combine, decode, factor, feature, parity, parse,
    public_rows, sign, span, verify,
)


def inject(blank, width, address, label, flip, bits, rhs=0):
    """Spend one independent example, including on the fair branch.
    flip is a trial sign held fixed across samples. bits(j) is fresh.
    """
    h, *extra = address
    assert len(extra) <= width < blank.q and 0 <= rhs < 1 << len(extra)
    u, v = bits(blank.width_bits), bits(blank.width_bits)
    data = [bits(blank.names+1) for _ in range(blank.q-1)]
    z = bits(1)
    if (u if v >= 4 else 0) == width:
        for j, row in enumerate(extra):
            data[j] = 2*row + (data[j] & 1)
        b = label ^ flip ^ z ^ (combine(data, rhs) & 1)
    else:
        b = bits(1)
    return blank.history(u, v, tuple(data), h, z), b


def convert(blank, trial, reply, width, rank, flip, bits):
    """Fixed (width,rank,flip), one ordinary observation, no rejection."""
    rows, h, z = parse(blank, trial)
    assert 0 <= rank <= width < blank.q
    frame = tuple(bits(width) for _ in range(rank))
    if len(rows) != width or len(factor(frame, width)[0]) != rank:
        return (bits(blank.D), *(bits(blank.names) for _ in frame)), bits(1)
    out, bit = feature(rows, h, z, reply, 1, bits(width), frame, 0)
    return out, bit ^ flip


def model(words):
    p = HashBody(3, [c for c in alphabet(3)
                     if sum((j < 0) << i for i, j in enumerate(c)) not in words])
    assert tuple(x for x in range(8) if p.verified(x)) == words
    return p


def first_test():
    blank = HashBody(3, ())
    for words in [(0, 1, 2, 3), (0, 1, 2, 4)]:
        p = model(words)
        # Transform the three raw partner words to row parities e1,0,0.
        x, y, z = words[1:]
        values = x, y ^ x, z ^ x
        for polarity, flip in product((0, 1), repeat=2):
            h = 37
            masks = (3, 0, 4)
            correct = parity(h & p.field.tag(0, p.t)) ^ parity(
                sum((a & b) << (3*j) for j, (a, b) in enumerate(zip(masks, values))))
            tape = iter([3, 4, 0, 0, 0, 5, 1, 11, 12, polarity])
            history, b = inject(blank, 3, (h, *masks), correct, flip, lambda _: next(tape), rhs=1)
            trials = public_rows(p, None, history)
            assert parse(blank, trials[b]) == ((6, 0, 8), h, polarity)
            good = [x for x in words if verify(p, history, b, trials[b],
                                               blank.complete(history, b, [x]))]
            assert good == [x for x in words if not (x & 4) and not parity(x & 3)
                            and b == polarity ^ parity(h & p.field.tag(x, p.t))]
            print(words, "z", polarity, "flip", flip, "arm", b, "passed", good)

def fwht(v):
    data = v.copy()
    stride = 1
    while stride < len(data):
        block = data.reshape(-1, 2, stride)
        x, y = block[:, 0].copy(), block[:, 1].copy()
        block[:, 0] = x+y
        block[:, 1] = x-y
        stride *= 2
    return data


def pack(rows):
    return sum(v << (4*i) for i, v in enumerate(rows))


def unpack(m, i):
    return tuple(i >> (4*j) & 15 for j in range(m))


@lru_cache(None)
def frames(m, r):
    return [l for l in product(range(1 << m), repeat=r)
            if len(span(l)) == 1 << r]


@lru_cache(None)
def basis(points):
    v = []
    for x in sorted(points):
        if x not in span(v):
            v.append(x)
    return tuple(v)


def spaces(ambient):
    d = len(ambient).bit_length()-1
    return {span(v) for v in product(ambient, repeat=d)}


@lru_cache(None)
def survival_spans(words):
    out = {}
    for t in range(1, 1 << len(words)):
        affine = tuple(2*x+1 for i, x in enumerate(words) if t >> i & 1)
        out[t] = span(affine)
    return out


@lru_cache(None)
def coefficient(words, m, u, space):
    # Sum the transformed survival indicators. The raw frequency has
    # zero offset bits after taking the quotient by the augmented tag.
    subsets = survival_spans(words)
    top = subsets[(1 << len(words))-1]
    d = len(top).bit_length()-1
    if not all(2*x in top for x in space):
        return F(0)
    assert parity(u)
    value = 0
    for t, points in subsets.items():
        if u & ~t or not all(2*x in points for x in space):
            continue
        power = len(words)-t.bit_count()+m*(d-(len(points).bit_length()-1))
        value += (-1)**(t.bit_count()+1) * (1 << power)
    assert value & 1
    return F(value, 1 << (len(words)-1+m*d))


def at_width(p, words, m):
    """Compute the original transform by summing over true labels at all
    masks followed by a Walsh transform on the complete raw affine matrix.
    """
    size = 16**m
    addr = [unpack(m, i) for i in range(size)]
    tags = [p.field.tag(x, p.t) for x in words]
    count = 1 << p.D
    order = np.arange(count)
    chi = np.array([[sign(h & tag) for h in order.tolist()] for tag in tags])
    odd = [i for i in range(16) if parity(i)]
    frequencies = {u: combine(tags, u) for u in odd}
    assert len(set(frequencies.values())) == 8
    target = {}
    for live in range(16):
        if not live:
            v = np.zeros(count, dtype=np.int64)
        else:
            hit = chi[[i for i in range(4) if live >> i & 1]]
            v = hit[0]*np.all(hit == hit[0], axis=0)
        spectrum = fwht(v)
        assert set(np.flatnonzero(spectrum)) <= set(frequencies.values())
        target[live] = spectrum
    lives = [sum(all(sign(a & (2*x+1)) == 1 for a in rows) << i
                 for i, x in enumerate(words)) for rows in addr]
    den = size*count
    l1 = 0
    orbits = 0
    # Bad replies on a named set of matrices break the row symmetry.
    flips = np.array([-1 if i % 11 == 4 else 1 for i in range(size)])
    score = F(sum(int(flips[j])*int(np.sum(target[s]**2)) for j, s in enumerate(lives)),
              den*count)
    assert score > 0
    cutoff = score**2 / 64
    discarded = retained = largest = F(0)
    mixed = 0
    for u, e in frequencies.items():
        assert decode(p, (e,)) in words
        hcoeff = np.array([target[s][e] for s in lives])
        raw = fwht(hcoeff)
        given = fwht(hcoeff*flips)
        l1 += sum(abs(int(i)) for i in raw)
        xstar = combine(words, u)
        classes = defaultdict(set)
        for j, rows in enumerate(addr):
            flat = span(tuple((a >> 1) ^ (xstar if a & 1 else 0) for a in rows))
            classes[flat].add(j)
            assert F(int(raw[j]), den) == coefficient(words, m, u, flat)
        for flat, whole in classes.items():
            y = basis(flat)
            rank = len(y)
            seen = set()
            for frame in frames(m, rank):
                adjusted = tuple(sum(((c >> i) & 1) << j for j, c in enumerate(frame))
                                 for i in range(m))
                for shift in range(1 << m):
                    rows = tuple(2*combine(y, b) ^ ((2*xstar+1) if shift >> i & 1 else 0)
                                 for i, b in enumerate(adjusted))
                    seen.add(pack(rows))
            assert seen == whole and len(seen) == len(frames(m, rank))*(1 << m)
            # Compare to the full force transform. A discarded orbit
            # pays its true scalar product once, even if signs cancel.
            a = coefficient(words, m, u, flat)
            b = F(sum(int(given[i]) for i in seen), den)
            if abs(a) < cutoff:
                discarded += a*b
            else:
                retained += a*b
                largest = max(largest, abs(b)/len(seen))
                assert 16 >= cutoff * 2**(m*(rank+1))
                mixed += len({int(given[i]) for i in seen}) > 1
            orbits += 1
    assert l1 <= den*((1 << len(words))-1)
    assert retained+discarded == score and abs(discarded) <= score/2
    assert largest >= score/32
    if m == 3:
        assert mixed and discarded
        print("asymmetric replies", score, "dropped", discarded, "mixed", mixed)
    print("exact transforms", words, m, den, "L1", F(l1, den), "orbits", orbits)


def compare(words):
    p = model(words)
    for m in range(4):
        at_width(p, words, m)
    matched = Counter()
    ambient = span(words)  # The first word is zero in both tests.
    for m in range(p.q):
        t = F(1, 1 << m)
        for space, u in product(spaces(ambient), range(16)):
            r = len(basis(space))
            if r > m or not parity(u):
                continue
            val = coefficient(words, m, u, space)
            assert val and abs(val) <= 16*t**(r+1)
            if words[-1] == 4:
                anchor = words[(u & -u).bit_length()-1]
                differences = [x ^ anchor for x in words if x != anchor]
                required = {v for v in range(8) if combine(differences, v) in space}
                outside = [j for j, x in enumerate(differences)
                           if not (u >> words.index(x ^ anchor) & 1)]
                exposed = sum(any(v >> j & 1 for v in required) for j in outside)
                a = u.bit_count()
                predicted = t**a * (-t/2)**exposed * (1-t/2)**(len(outside)-exposed) / (1 << (a-1))
            else:
                predicted = t**3/8 if u.bit_count() == 3 else (
                    t-3*t**2/2+5*t**3/8, -t**2/2+5*t**3/8, 5*t**3/8)[r]
            assert predicted == val
            matched[m] += 1
    print("all widths", words, dict(matched), "total", sum(matched.values()))


def signed(words):
    # Check every compatible normalized subspace on the two source
    # examples, including active and unused rows and both polarities.
    p, blank, no = model(words), HashBody(3, ()), HashBody(3, alphabet(3))
    rng = Random(1829)
    stats = Counter()
    tags = [p.field.tag(x, p.t) for x in words]
    for space in sorted(spaces(span(words)), key=lambda s: (len(s), sorted(s))):
        y = basis(space)
        rank = len(y)
        for width in sorted({rank, p.q-1}):
            for pol, test in product((0, 1), repeat=2):
                u = rng.choice([i for i in range(16) if parity(i)])
                e = combine(tags, u)
                flip = int(coefficient(words, width, u, space) < 0)
                g = tuple(rng.getrandbits(3) for _ in y)
                h = rng.getrandbits(p.D)
                sample = (h, *g)
                label = parity(h & e) ^ (sum(parity(a & b) for a, b in zip(g, y)) & 1)
                errors = test ^ pol
                full = tuple(rng.getrandbits(4) for _ in range(p.q-1))
                v = 4 if test else 3
                active = width if test else 0
                fair = rng.getrandbits(1)
                data = iter([width, v, *full, pol, fair])
                history, b = inject(blank, width, sample, label ^ errors, flip, lambda _: next(data))
                replaced = list(full)
                if active == width:
                    replaced[:rank] = [2*a+(c & 1) for a, c in zip(g, full)]
                    assert b == label ^ errors ^ flip ^ pol
                else:
                    assert b == fair
                assert history == blank.history(width, v, tuple(replaced), h, pol)
                for reader in (p, no):
                    arms = public_rows(reader, None, history)
                    for flag in [b, 1-b]:
                        assert parse(blank, arms[flag]) == (tuple(replaced[:active]), h, pol)
                        out, bit = convert(blank, arms[flag], flag, width, rank, test, rng.getrandbits)
                        assert len(out) == rank+1 and bit in (0, 1)
                        for x in words:
                            actual = verify(reader, history, flag, arms[flag],
                                            blank.complete(history, flag, [x]))
                            expected = reader is p and all(
                                not parity(a & (2*x+1)) for a in replaced[:active])
                            expected &= flag == pol ^ parity(h & p.field.tag(x, p.t))
                            assert actual == expected
                            stats["trials"] += 1
                            stats["passed"] += actual
    print("signed", words, stats)


def high_rank():
    # Zero and r unit vectors satisfy a proper ternary source. A width r
    # observation addressing the full diagonal has the stated tiny overlap.
    for r in range(3, 10):
        n = r+1
        clauses = []
        for i in range(1, r+1):
            for j in range(i+1, r+1):
                clauses.extend([(-i, -j, n), (-i, -j, -n)])
        clauses.extend([(-n, i, j) for i in (1, -1) for j in (2, -2)])
        words = (0, *(1 << i for i in range(r)))
        assert words == tuple(x for x in range(1 << n)
            if all(any((x >> (abs(j)-1) & 1) ^ (j < 0) for j in c) for c in clauses))
        full = span(words[1:])
        for m in (r, r+1, 2*r):
            assert coefficient(words, m, 1, full) == F((-1)**r, 1 << (m*(r+1)+r))
    print("full-rank examples through nine nonzero words")


if __name__ == "__main__":
    first_test()
    for support in [(0, 1, 2, 3), (0, 1, 2, 4)]:
        compare(support)
        signed(support)
    high_rank()
