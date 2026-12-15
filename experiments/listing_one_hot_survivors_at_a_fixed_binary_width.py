"""List typical signed one-per-triple fibers from a fresh one-output decoder.

The decoder takes the same signed source chart, with affine rows at the same
width. The indexed entry wrapper supplies both re-encoded activation trials.
The auxiliary rows used to change the query are never supplied to it.
"""
from fractions import Fraction
from math import ceil

from one_hot_hashes_at_a_given_right_side import lift, original_trial, parity, works


def chart(p):
    """Recover the signed cyclic action from the five forbidden patterns."""
    forbidden = {}
    for row in p.source:
        order = tuple(sorted(abs(x)-1 for x in row))
        value = sum(1 << i for i, pos in enumerate(order) if -pos-1 in row)
        forbidden.setdefault(order,set()).add(value)
    blocks = tuple(sorted(forbidden))
    if sorted(j for triple in blocks for j in triple) != list(range(p.names)):
        raise ValueError("not a partition")
    flip = 0
    for block in blocks:
        choices = [x for x in range(8) if set(range(8))-forbidden[block]
                   == {x ^ 1, x ^ 2, x ^ 4}]
        if len(choices) != 1:
            raise ValueError("not signed one-hot")
        flip |= sum(1 << j for i, j in enumerate(block) if choices[0] >> i & 1)
    return blocks, flip


def rotate(a, blocks, digits, inverse=False):
    b = 0
    for triple in blocks:
        digits, step = divmod(digits, 3)
        for j, i in enumerate(triple):
            if a >> i & 1:
                b |= 1 << triple[(j-step if inverse else j+step) % 3]
    return b


def query(rows, blocks, flip, digits, C, R, guess):
    """The low bit of a row is its right side. Guess bit j stands for R[j] x."""
    offset = flip ^ rotate(flip, blocks, digits)
    result = []
    for row, c in zip(rows, C, strict=True):
        a = row >> 1
        d = (row & 1) ^ parity(c & guess)
        for j, r in enumerate(R):
            if c >> j & 1:
                a ^= r
        b = rotate(a, blocks, digits)
        result.append((b << 1) | (d ^ parity(b & offset)))
    return tuple(result)


def cost(M, B, epsilon, eta):
    """Integer caps for exact planted success epsilon and both failure targets eta."""
    if not 0 < epsilon <= 1 or not 0 < eta <= 1:
        raise ValueError
    epsilon, eta = Fraction(epsilon), Fraction(eta)
    z = (1+Fraction(M, 1 << B))/eta**2
    ell = 0
    while 4**ell * epsilon < 8*z:
        ell += 1
    # exp(-R*epsilon/4) <= 2^(-R*epsilon/4)
    trials = ceil(4*ceil(2*z).bit_length()/epsilon)
    return ell, trials


def collect(p, rows, decoder, ell, trials, rng):
    """Return a deduplicated list. Each call returns a candidate or None."""
    blocks, flip = chart(p)
    M = 3**len(blocks)
    out = set()
    for _ in range(trials):
        digits = rng.getrandbits((M-1).bit_length())
        if digits >= M:
            digits = 0
        C = [rng.getrandbits(ell) for _ in rows]
        R = [rng.getrandbits(p.names) for _ in range(ell)]
        for guess in range(1 << ell):
            challenge = query(rows, blocks, flip, digits, C, R, guess)
            v = decoder(challenge)
            if v is None or not p.verified(v) or not works(challenge,v):
                continue
            x = rotate(v ^ flip, blocks, digits, True) ^ flip
            if p.verified(x) and works(rows, x):
                out.add(x)
    return sorted(out)


def public_list(n, trials, decoder, epsilon, eta, rng, *, caps=None):
    """The explicit caps override is for finite controls only."""
    p, h, rows, mask, z = original_trial(n, trials)
    M = 3**len(chart(p)[0])
    ell, count = cost(M, len(rows), epsilon, eta) if caps is None else caps

    body = trials[0][p.mark:]

    def numbered(new):
        changed = p.history(len(rows), 4, list(new)+[0]*(p.q-1-len(new)), 0, 0)
        return decoder(tuple(tuple((i,1+x,1+x) for i,x in enumerate((*changed,b)))+body
                             for b in (0,1)))

    return [lift(p, h, rows, mask, z, x, trials)
            for x in collect(p, rows, numbered, ell, count, rng)]
