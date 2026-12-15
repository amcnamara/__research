"""All reachable buckets, signed planted law and actual replacement prefixes."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from one_hot_hashes_at_a_given_right_side import (
    HashBody, lift, list_step, new_trial, original_trial, parity, public_rows,
    reverse, verify, weights, works,
)
from one_activation_body_for_all_hashes_and_parity_masks import vector_sum


def make(k):
    flip = (0b100011101 & ((1 << (3*k))-1))
    source = []
    for i in range(k):
        for x in range(8):
            if (x ^ ((flip >> (3*i)) & 7)).bit_count() != 1:
                source.append(tuple((-1)**(x >> j & 1)*(1+3*i+j) for j in range(3)))
    words = sorted(flip ^ sum(1 << (3*i+j) for i, j in enumerate(choices))
                   for choices in product(range(3), repeat=k))
    p = HashBody(k*3, source)
    assert words == [x for x in range(1 << p.names) if p.verified(x)]
    basis = {}
    for x in words:
        y = p.field.tag(x, p.t)
        while y and y.bit_length() in basis:
            y ^= basis[y.bit_length()]
        assert y
        basis[y.bit_length()] = y
    return p, words


def all_buckets(k, p, words):
    M = len(words)
    B = M.bit_length()-1
    keep = Counter(sum(1 << i for i, x in enumerate(words) if works((a,), x))
                   for a in range(1 << (p.names+1)))
    assert len(keep) == 2**(2*k+1) and set(keep.values()) == {2**k}
    energy = sum(not (x ^ y ^ z ^ w) for x, y, z, w in product(words, repeat=4))
    assert energy == 21**k
    w = weights(k, p.q)
    layer = Counter({(1 << M)-1: 1})
    live, forced, single = [], [], []
    for m in range(p.q):
        pop = Counter()
        for S, c in layer.items():
            pop[S.bit_count()] += c
        den = len(keep)**m
        pi = F(1, 1 << m)
        lam = M*pi
        assert sum(pop.values()) == den and sum(x*c for x,c in pop.items()) == lam*den
        fourth = sum(c*(x-lam)**4 for x, c in pop.items())/den
        pair = pi*(1-pi)
        dependent = energy - M - 3*M*(M-1)
        assert fourth == (M*pair*(1-3*pair)+3*M*(M-1)*pair**2
                          + dependent*pi**3*(1-pi))
        assert fourth <= lam+3*lam**2+F(7, 9)**k*lam**3
        f = sum(F(c, den << (x-1)) for x, c in pop.items() if x)
        fp = sum(F(c*x, den << (x-1)) for x, c in pop.items() if x)/lam
        dead = F(pop[0], den)
        live.append(1-dead)
        single.append(F(pop[1], den))
        forced.append(f)
        # Planted y is uniform over all entries of each nonempty cell.
        assert sum(F(c*x, den)/lam/x for x,c in pop.items() if x) == live[-1]/lam
        if B-1 <= m <= B+1:
            print("width, supports, dead, singleton, forced U/P", m, len(layer),
                  dead, single[-1], f, fp)
        if m == p.q-1:
            break
        nxt = Counter()
        for S, c in layer.items():
            for row in keep:
                nxt[S & row] += c
        layer = nxt
    # Every target width, every challenge width, even near q.
    for b in range(p.q):
        r = min(1, F(M, 1 << b))
        for m in range(p.q):
            t = F(1, 1 << max(b-m, 0))
            assert forced[m]*r <= 176*t*w[m]**2
            assert t*live[m] <= live[b]
    law = Counter((u if v >= 4 else 0) for u,v in product(range(p.q), repeat=2))
    aggregate = sum(law[m]*forced[m] for m in law)
    # An ideal decoder of the first B rows used only at B+2. It takes
    # its first survivor and will ignore all added rows until verification.
    # For exact signed score retain the first survivor at B in this second DP.
    width = B+2
    layer = Counter({(1 << M)-1: 1})
    for _ in range(B):
        nxt = Counter()
        for S,c in layer.items():
            for R in keep:
                nxt[S & R] += c
        layer = nxt
    # For S at width B each new row preserves its first word with probability 1/2.
    # Track only such branches, all others return a fair coin.
    tagged = Counter()
    for S,c in layer.items():
        if S:
            tagged[S, S & -S] = c
    for _ in range(width-B):
        nxt = Counter()
        for (S, first), c in tagged.items():
            for R in keep:
                if first & R:
                    nxt[S & R, first] += c
        tagged = nxt
    den = len(keep)**width
    survive = F(sum(tagged.values()),den)
    assert survive == live[B]/4
    mass = sum(F(c, den << (S.bit_count()-1)) for (S,_),c in tagged.items())
    assert mass >= survive - F(M*(M-1),2 << (2*width))
    print("target, off-width, restored, conditional bias, total forced", B, width,
          survive, law[width]*mass/aggregate, aggregate/p.q**2)


def physical(k, p, words):
    rng = Random(136+k)
    B = len(words).bit_length()-1
    # Require the first literal of each triple to be false, including its sign.
    A = tuple((2 << (3*i)) + ((0b100011101 >> (3*i)) & 1) for i in range(k))+(0,)
    assert len(A) == B
    rows = list(A)+[rng.getrandbits(p.names+1) for _ in range(p.q-1-B)]
    in_target = [x for x in words if works(A, x)]
    outside = next(x for x in words if not works(A,x))
    assert len(in_target) == 2**k
    print("names, prefix, active, independent labels", p.n, p.prefix, len(p.base), len(words))
    reads = 0
    for use in (B-2, B+2):
        while True:
            seed = new_trial(p, A, use, rng)
            u, v, C, flip = seed
            present = [x for x in words if works(C[:use], x)]
            common = [x for x in present if works(A,x)]
            if common and sum(x > min(common) for x in present) >= 2:
                break
        take = [min(common)]+[x for x in present if x > min(common)][:2]
        assert len(take) == 3
        label = vector_sum(p.field.tag(x, p.t) for x in take)
        assert p.field.unpack(label,p.t) == take
        assert label not in [p.field.tag(x, p.t) for x in words]

        def respond(h):
            nonlocal reads
            reads += 1
            mask = sum(a << i for i,a in enumerate(h[p.start:-1]))
            return (-1)**parity(mask & label)

        # High threshold to test a prescribed pure character. General
        # inverse-polynomial thresholds and table construction cost extra.
        x = list_step(p, seed, respond, F(1), rng)
        assert x == take[0]
        mask = rng.getrandbits(p.D)
        for z in range(2):
            h = p.history(B, 5, rows, mask, z)
            trials = public_rows(p, None, h)
            got, pin, orig, hh, zz = original_trial(3*k, trials)
            assert (pin, orig, hh, zz) == (h, A, mask, z)
            assert set(got.source) == set(p.source)
            assert lift(got, pin, orig, hh, zz, outside, trials) is None
            answer, bit, full = lift(got, pin, orig, hh, zz, x, trials)
            assert answer == x and bit == z ^ parity(mask & p.field.tag(x, p.t))
            bad = got.complete(h, 1-bit, [x])
            assert not verify(got, h, 1-bit, trials[1-bit], bad)
            a = parity(mask & p.field.tag(outside, p.t)) ^ z
            assert not verify(got, h, a, trials[a], got.complete(h,a,[outside]))
            assert reverse(p, A+(0,0), mask,z,B,B+2,lambda _: x,rng) == bit
        print("challenge width, triple, restored", use, take, x)
    print("chosen-mask probes", reads)


if __name__ == "__main__":
    for size in (2, 3):
        body, W = make(size)
        all_buckets(size, body, W)
        physical(size, body, W)
