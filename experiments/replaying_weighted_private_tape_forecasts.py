"""Independent finite check of the clipped private-view sampler recursion.

Coarse constants expose the rounding and clipping branches on purpose.
They exercise the identities, not the asymptotic approximation guarantee.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

# The prover predicts the first tape bit, sees its true value and then
# predicts the second tape bit. Both predictions must be right. The full
# path for a winning tape xy is x x y x y, with verifier positions 1,3,4.
# S gives these accepted paths the subprobability masses below. On
# rejection (1/8) it uses a fixed losing path, also the timeout fallback.
mu = {(x, x, y, x, y): F(k, 8)
      for (x, y), k in zip(product((0,1), repeat=2), [1,1,2,3])}
fallback = (0,1,0,1,1)
eta, k = F(1, 2), F(1, 4)
calls = 3


def sampler(weights):
    # Integrate over the private randomness of the whole previous run.
    hits = {u: mu[u]*sum(p*w for (w, _), p in states.items())
            for u, states in weights.items()}
    m = sum(hits.values())
    # Advance one bounded attempt at a time rather than assume
    # normalization by m, which is undefined on certain schedules.
    h = defaultdict(F)
    alive = F(1)
    for _ in range(calls):
        for u, p in hits.items():
            h[u] += p*alive
        alive *= 1-m
    h[fallback] = alive
    assert sum(h.values()) == 1
    if m:
        assert all(h[u] == (1-(1-m)**calls)*hits[u]/m for u in hits)
        assert sum(abs(h[u]-hits[u]/m) for u in hits) == alive
    else:
        assert alive == 1
    return h, m


def outcomes(u, h):
    # Two independent empirical draws per observed verifier bit.
    dist = {F(4): F(1)}
    for i in (1, 3, 4):
        p = sum(m for v,m in h.items() if v[:i] == u[:i])
        ok = sum(m for v,m in h.items() if v[:i+1] == u[:i+1])
        q = ok/p if p else F(1, 2)
        nxt = defaultdict(F)
        for z, w in dist.items():
            for x, y in product((0,1), repeat=2):
                nxt[z*(x+y)/2] += w*(q if x else 1-q)*(q if y else 1-q)
        dist = nxt
    assert sum(dist.values()) == 1
    return {-k*z:p for z,p in dist.items() if p}


def check(schedule):
    states = {u: {(F(0), F(0)): F(1)} for u in mu}
    random = clip_low = clip_high = zero = False
    price = F(0)
    for hi in schedule:
        if hi:
            h, m = sampler(states)
            zero |= m == 0
        for u in mu:
            gains = outcomes(u, h) if hi else {F(1): F(1)}
            nxt = defaultdict(F)
            for (w, total), p in states[u].items():
                for g, q in gains.items():
                    unbounded = w+eta*g
                    new = max(F(0), min(F(1), unbounded))
                    clip_low |= unbounded < 0
                    clip_high |= unbounded > 1
                    price += mu[u]*p*q*w*g
                    nxt[new, total+g] += p*q
            assert sum(nxt.values()) == 1
            random |= len({w for (w,_) in nxt}) > 1
            states[u] = nxt
    best = sum(mu[u]*p*max(0,total) for u,d in states.items()
               for (w,total),p in d.items())
    assert best <= price+sum(mu.values())*(1/(2*eta)+len(schedule)*eta/2)
    return random, clip_low, clip_high, zero


if __name__ == "__main__":
    rows = [check(s) for s in product((0,1), repeat=5)]
    counts = list(map(sum, zip(*rows)))
    assert all(counts)
    print("schedules", len(rows), "random, clip low/high, zero", *counts)
