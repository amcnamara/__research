"""Change the public hash prefix while solving the supplied triple-product bucket.

The input consists of public activations, signed history pins and the old length.
Each fresh reader call is already capped. No solutions are supplied to the reduction.
"""
from fractions import Fraction
from math import ceil
from random import Random

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from passive_histories_on_a_public_noise_verifier import read_source


def works(rows, x):
    return all(not parity(row & (2*x+1)) for row in rows)


def weights(k, q):
    center = (3**k).bit_length()-1
    return [Fraction(1, 1 << (abs(m-center)//2)) + Fraction(1, 1 << (k//6))
            for m in range(q)]


def choose(w, rng):
    """Bounded bits. Every index gets at least half its normalized mass."""
    den = max(f.denominator for f in w)
    scaled = [int(f*den) for f in w]
    assert all(s == f*den > 0 for s, f in zip(scaled, w, strict=True))
    r = rng.getrandbits((sum(scaled)-1).bit_length())
    for i, s in enumerate(scaled):
        if r < s:
            return i
        r -= s
    return 0


def new_trial(p, original, m, rng):
    options = [(u, v) for u in range(p.q) for v in range(p.q)
               if (0 if v < 4 else u) == m]
    u, v = options[choose([Fraction(1)]*len(options), rng)]
    R = list(original[:m])
    R += [rng.getrandbits(p.names+1) for _ in range(p.q-1-len(R))]
    return u, v, R, rng.getrandbits(1)


def original_trial(n, trials, *, allow_free=False):
    """Ordered public layout only. Decode even the dormant rows, then check both arms."""
    chart = HashBody(n, [])
    h = tuple(a-1 for i, a, b in trials[0][:chart.prefix])
    source = read_source(chart, trials[0])
    p = HashBody(n, source)
    if ((not allow_free and n % 3) or any(v not in (0, 1) for v in h)
            or trials != public_rows(p, None, h)):
        raise ValueError("wrong public layout")

    def block(i, w):
        return sum(h[i+j] << j for j in range(w))

    w = p.width_bits
    B = block(0, w) if block(w, w) >= 4 else 0
    rows = tuple(block(2*w+i*(n+1), n+1) for i in range(B))
    return p, h, rows, block(p.start, p.D), h[-1]


def list_step(p, seed, corrected, threshold, rng):
    """Use fresh signed answers. Test membership before returning any candidate."""
    u, v, rows, z = seed
    used = rows[:u] if v >= 4 else []
    if not 0 < threshold <= 1:
        raise ValueError
    ell = ceil(4*(p.D+1)/threshold**2).bit_length()
    masks = [0]
    for _ in range(ell):
        b = rng.getrandbits(p.D)
        masks += [a ^ b for a in masks]
    reads = []
    for e in [0] + [1 << j for j in range(p.D)]:
        reads.append([0]+[corrected(p.history(u, v, rows, mask ^ e, z))
                          for mask in masks[1:]])
    for row in reads:
        s = 1
        while s < len(row):
            for start in range(0, len(row), 2*s):
                for i in range(start, start+s):
                    row[i], row[i+s] = row[i]+row[i+s], row[i]-row[i+s]
            s *= 2
    for sums in zip(*reads, strict=True):
        label = sum(int(t*sums[0] < 0) << i for i, t in enumerate(sums[1:]))
        for x in p.field.unpack(label, p.t) or ():
            if p.verified(x) and works(used, x):
                return x
    return None


def lift(p, h, original, mask, z, x, trials):
    if x is None or not p.verified(x) or not works(original, x):
        return None
    b = z ^ parity(mask & p.field.tag(x, p.t))
    full = p.complete(h, b, [x])
    if not verify(p, h, b, trials[b], full):
        raise ValueError("invalid full response")
    return x, b, full


def from_reader(n, trials, reader, delta, rng: Random):
    """One classical attempt. Reader receives both numbered arms at each call."""
    p, h, original, mask, z = original_trial(n, trials)
    m = choose(weights(n//3, p.q), rng)
    seed = new_trial(p, original, m, rng)

    def corrected(history):
        return (-1)**(history[-1] ^ reader(public_rows(p, None, history)))

    x = list_step(p, seed, corrected, Fraction(3, 128*p.q)*delta, rng)
    return lift(p, h, original, mask, z, x, trials)


def reverse(p, rows, mask, z, B, only, decoder, rng):
    """One prescribed, strictly longer active width. Decoder only sees the B-prefix."""
    if not B < only < p.q:
        raise ValueError
    if len(rows) == only:
        x = decoder(tuple(rows[:B]))
        if x is not None and p.verified(x) and works(rows, x):
            return z ^ parity(mask & p.field.tag(x, p.t))
    return rng.getrandbits(1)
