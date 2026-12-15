"""Remove the seed of an ordinary two-witness sample. Only the observed
label, prefix, public dimensions, and fresh bits enter convert().
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

import numpy as np

from simulating_repeated_coherent_records_at_one_public_hash import (
    HashBody, alphabet, combine, parity, public_rows, verify
)


def parse(template, trial):
    """Only prefix pins are needed from the received signed layout."""
    h = tuple(a-1 for i, a, b in trial[:template.prefix])
    assert tuple(trial[:template.prefix]) == tuple((i, x+1, x+1) for i, x in enumerate(h))
    w, d = template.width_bits, template.names+1

    def val(at, size):
        return sum(h[at+i] << i for i in range(size))

    m = val(0, w) if val(w, w) >= 4 else 0
    return (tuple(val(2*w+j*d, d) for j in range(m)),
            val(template.start, template.D), h[-1])


def shift(rows, mask, label, z, r, u):
    """Return both potential addresses and bits before zero-arm handling."""
    first, second = combine(rows, r), combine(rows, u)
    out = mask ^ (first & ~1)
    sign = label ^ z ^ (first & 1)
    return out, sign, second >> 1, sign ^ 1 ^ (second & 1)


def convert(template, trial, label, pair, bits):
    """bits(j) supplies j fresh fair bits, including bits(0)=0."""
    rows, mask, z = parse(template, trial)
    m = len(rows)
    r = bits(m)
    u = bits(m)
    a, b, c, d = shift(rows, mask, label, z, r, u)
    if pair:
        if u == 0:
            return bits(template.D+template.names), bits(1)
        return a | (c << template.D), d
    return a, (bits(1) if u == 0 and bits(1) else b)


def widths(q):
    law = Counter(0 if v < 4 else u for u, v in product(range(q), repeat=2))
    single = both = hidden = 0
    for m, count in law.items():
        t, weight = F(1, 1 << m), F(count, q*q)
        s, d = 2*t*(1-t), t*t/2
        single += weight*s
        both += weight*d
        hidden += weight*min(s/2, d)
    p = single+both
    assert p == F(2, q)+F(2*(q-4), q*q)*(1-F(1, 1 << q))**2
    assert single/2 <= both
    assert hidden == both-F(law[0], 2*q*q)
    print(f"q={q} force={float(p):.10f} raw={float(single/2/p):.10f} "
          f"at-each-width={float(hidden/p):.10f}")
    return p


def check_width(p, m):
    """Use every active row string, mask, polarity, and both row sums.
    Keep observed bits fixed under the auxiliary coin sums.
    """
    n, N = p.names, 1 << p.D
    mask = np.arange(N, dtype=np.int64)
    par = np.fromiter(map(parity, range(N)), dtype=np.int64)
    words = (1, 4)
    tags = [p.field.tag(x, p.t) for x in words]
    signs = np.array([1-2*par[mask & t] for t in tags])
    K = 1 << m
    # Hostile response as a multiple of 1/den, in polarity-stripped signs.
    den = 2*max(K-1, 1)
    singles = np.zeros(N, dtype=np.int64)
    pair = np.zeros((1 << n, N), dtype=np.int64)
    hits = np.zeros_like(pair)
    cases = Counter()
    raw_hits = np.zeros(N, dtype=np.int64)
    joint = np.int64(0)
    count = 0
    for rows in product(range(1 << (n+1)), repeat=m):
        lives = tuple(all(not parity(a & (1+2*x)) for a in rows) for x in words)
        for z in (0, 1):
            cases[lives] += 1
            if sum(lives) == 1:
                forced = signs[lives.index(True)]
                hard = forced
            elif all(lives):
                forced = (signs[0]+signs[1])//2
                hard = -den*forced if m else forced*0
            else:
                forced = mask*0
                hard = mask*0
            joint += np.sum(forced*hard)
            # The proof is linear in the measured answer. Check each
            # deterministic sign with completely arbitrary dead/flexible bits.
            label = par[(37*mask+sum(rows)+2*z) % N]
            expected = (1-2*(label ^ z))*forced
            tally = mask*0
            for r, u in product(range(K), repeat=2):
                a, b, c, d = shift(rows, mask, label, z, r, u)
                # Multiply the expected score by 2. When u=0, keep
                # each first reply with probability half and drop the pair.
                for j, t in enumerate(tags):
                    tally += (1+int(u != 0))*(1-2*(b ^ par[a & t]))
                    if u:
                        tally += 1-2*(d ^ par[a & t] ^ parity(c & words[1-j]))
                raw_hits[a] += 1
                singles[a] += (1+int(u != 0))*hard*(1-2*parity(combine(rows, r) & 1))
                if u:
                    # Second raw sample needs the same measured label,
                    # the opposite sign, and both hash constants.
                    hits[c, a] += 1
                    pair[c, a] -= hard*(1-2*parity(combine(rows, r ^ u) & 1))
                count += N
            assert np.array_equal(tally, 2*K*K*expected)
    assert not singles.any()
    assert np.ptp(raw_hits) == 0 and np.ptp(hits) == 0
    if m:
        assert len(cases) == 4 and hits.min() > 0
    # The zero-u part of each pair law has independent fair output.
    total = sum(cases.values())*N
    coeff = []
    for i in range(2):
        character = np.outer(1-2*par[np.arange(1 << n) & words[1-i]], signs[i])
        coeff.append(F(int(np.sum(pair*character)), den*total*K*K))
    assert joint == 0 if not m else F(int(joint), den*total) == F(1, 2*K*K)
    assert sum(coeff)/2 == F(int(joint), den*total)
    if m:
        # The full conditional answer function is exactly a sum of the
        # two partner characters. One bit of projection can isolate one.
        chars = [np.outer(1-2*par[np.arange(1 << n) & words[1-i]], signs[i])
                 for i in range(2)]
        assert np.array_equal(pair*(1 << n)*N*2, den*total*(chars[0]+chars[1]))
        flat = pair.ravel()
        a = np.arange(len(flat))
        for i in range(2):
            bit = 1 << (p.D + (0 if i else 2))
            assert np.array_equal((flat-flat[a ^ bit])*(1 << n)*N, den*total*chars[i].ravel())
    print(f"{m=} {count=} all four classes={len(cases) == 4} "
          f"single=0 pair=({coeff[0]},{coeff[1]})")
    return count


def signed(p):
    blank, neg = HashBody(p.names, ()), HashBody(p.names, alphabet(p.names))
    rng = Random(1790)
    verified = accept = converted = 0
    residues = Counter()
    for rows in ((2,), (3,), (4,), (5,), (2, 2), (2, 3), (4, 6), (8, 1)):
        full = rows+tuple(rng.randrange(16) for _ in range(p.q-1-len(rows)))
        for v in [3, 4]:
            for z, h in product((0, 1), (0, 1, 2, 17, 1023)):
                y = p.history(len(rows), v, full, h, z)
                active = rows if v == 4 else ()
                arms = public_rows(p, None, y)
                assert parse(blank, arms[0]) == parse(blank, arms[1]) == (active, h, z)
                live, answers = [], set()
                for model in (p, neg):
                    trial = arms if model is p else public_rows(model, None, y)
                    for x in [1, 4]:
                        survives = all(not parity(a & (2*x+1)) for a in active)
                        bit = parity(h & p.field.tag(x, p.t)) ^ z
                        if survives and model is p:
                            live.append(x)
                            answers.add(bit)
                        for b in range(2):
                            found = verify(model, y, b, trial[b], model.complete(y, b, [x]))
                            assert found == (model is p and survives and bit == b)
                            verified += 1
                            accept += found
                residues[tuple(live), len(answers)] += 1
                for pair, b in product((False, True), (0, 1)):
                    address, response = convert(blank, arms[b], b, pair, rng.getrandbits)
                    assert response in (0, 1) and 0 <= address < 1 << (p.D+pair*p.names)
                    converted += 1
    assert len(residues) == 5
    print(f"signed rows {verified=} {accept=} {converted=}", sorted(residues.items()))



def from_lpn(template, u, v, hashes, mask, label, partner, z, fair):
    """Build a new passive observation. All arguments except mask, label and
    partner are public or ordinary independent fair coins. Partner is the
    extra mask on a second word, or None in the single-word channel.
    """
    m = u if v >= 4 else 0
    if partner is None:
        b = z ^ label
    elif m == 1:
        a = hashes[0] & 1
        hashes = (a+2*partner,) + tuple(hashes[1:])
        b = z ^ label ^ a ^ 1
    else:
        b = fair
    return template.history(u, v, hashes, mask, z), b


def reverse(p):
    """The exact width-one active weight before multiplying by iid noise."""
    blank = HashBody(p.names, ())
    N = 1 << p.D
    words, printed = (1, 4), 0
    for x, y in ((1, 4), (4, 1)):
        total = Counter()
        law = Counter()
        tag = p.field.tag(x, p.t)
        for g, a, z in product(range(8), range(2), range(2)):
            hashes = (a,)+(0,)*(p.q-2)
            live = tuple(w for w in words if parity(g & w) == a)
            for h in range(N):
                raw = parity(h & tag) ^ parity(g & y)
                # Noiseless computation; flipping the observation reverses
                # each sign below, multiplying the mean by the noise bias.
                history, b = from_lpn(blank, 1, 4, hashes, h, raw, g, z, 0)
                first = sum(history[2*p.width_bits+i] << i for i in range(4))
                law[first, h, z] += 1
                assert first == a+2*g
                bits = {parity(h & p.field.tag(w, p.t)) ^ z for w in live}
                if len(bits) == 1:
                    total[live] += 1-2*(b ^ next(iter(bits)))
                if h in (0, 333):
                    trial = public_rows(p, None, history)
                    assert parse(blank, trial[b]) == ((a+2*g,), h, z)
                    for w in words:
                        full = p.complete(history, b, [w])
                        assert verify(p, history, b, trial[b], full) == (
                            w in live and b == z ^ parity(h & p.field.tag(w, p.t)))
                        printed += 1
        assert len(law) == 32*N and max(law.values()) == 1
        assert total[(x,)] == 8*N and total[(y,)] == 0 and total[words] == -4*N
        assert F(sum(total.values()), 32*N) == F(1, 8)
    print("reverse width one", len(law), "prefixes each order, signed checks", printed)

if __name__ == "__main__":
    # The printed literals use the source's little-endian convention.
    model = HashBody(3, [c for c in alphabet(3) if c not in ((-1, 2, 3), (1, 2, -3))])
    assert [x for x in range(8) if model.verified(x)] == [1, 4]
    for q in (8, 16, 32, 128, 1024):
        widths(q)
    print("all shifts", sum(check_width(model, m) for m in range(3)))
    signed(model)
    reverse(model)
