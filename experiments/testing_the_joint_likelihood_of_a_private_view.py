"""Exhaust the 256 paths of a private verifier. All scores are rational.

A path interleaves three prover bits and two verifier bits, followed by
the verifier's private tape. Only the last three positions are hidden
throughout the interaction. Every prover bit is chosen without reading them.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

bits = (0, 1)
words = tuple(product(bits, repeat=8))
tapes = tuple(product(bits, repeat=3))
p_slots = (0, 2, 4)
v_slots = (1, 3, 5, 6, 7)


def consistent(w):
    a, b, c, d, _, x, y, z = w
    return b == (x ^ (a & y)) and d == (z ^ (c & x & y))


def accept(w):
    a, b, c, d, e = w[:5]
    return consistent(w) and (a, c, e) == (0, b, d)


def law(g):
    return {w: F(g(w)) for w in words}


def normalized(g):
    total = sum(g.values())
    return {w: x/total for w, x in g.items()}


def prefix(g):
    mass = defaultdict(F)
    for w, value in g.items():
        for i in range(9):
            mass[w[:i]] += value
    return mass


def posterior(mass, h):
    if mass[h]:
        return mass[h + (1,)] / mass[h]
    # Adversarial fallback when the simulator gives this prefix zero mass.
    return F(1-h[3] if len(h) == 4 else 0)


def product_prob(w, slots, forecast):
    return prod(forecast(w[:i]) if w[i] else 1-forecast(w[:i]) for i in slots)


def physical(prover):
    # Integrate causal responses against each actual private tape.
    out = defaultdict(F)
    for x, y, z in tapes:
        for a, c, e in product(bits, repeat=3):
            b = x ^ (a & y)
            d = z ^ (c & x & y)
            w = (a, b, c, d, e, x, y, z)
            out[w] += product_prob(w, p_slots, prover)/8
    assert sum(out.values()) == 1
    return law(out.__getitem__)


def expectation(g, fn):
    return sum(m*fn(w) for w, m in g.items() if m)


def tv(g, h):
    return sum(abs(g[w]-h[w]) for w in words)/2


def check(target, p, forecast, honest):
    # The two laws are computed by independent paths. D even allows
    # inconsistent verifier choices. T always goes through the verifier.
    d = law(lambda w: product_prob(w, p_slots, p)*product_prob(w, v_slots, forecast))
    t = physical(p)
    assert sum(d.values()) == sum(target.values()) == 1
    ratio = law(lambda w: 8*product_prob(w, v_slots, forecast))
    for w in words:
        if consistent(w):
            assert d[w] == ratio[w]*t[w]
    score = law(lambda w: ratio[w]/(1+ratio[w]) if consistent(w) else 1)
    assert expectation(honest, ratio.__getitem__) <= 1
    assert expectation(honest, score.__getitem__) <= F(1, 2)
    triangle = sum((d[w]-t[w])**2/(d[w]+t[w]) for w in words if d[w]+t[w])
    assert expectation(d, score.__getitem__) == F(1, 2)+triangle/4
    assert triangle >= 2*tv(d, t)**2
    # Chain comparison charged only against prefixes of the target.
    m = prefix(target)
    cost = sum(m[h]*abs((p if len(h) in p_slots else forecast)(h)-posterior(m, h))
               for h in tuple(m) if len(h) < 8)
    assert tv(d, target) <= cost
    for b in (F(1, 16), F(3, 8), F(3, 4), F(1)):
        k = F(1, 32)
        cap = law(lambda w: min(1, k*ratio[w]) if consistent(w) else 1)
        assert expectation(honest, cap.__getitem__) <= k
        for w in words:
            assert d[w] * cap[w] >= k*(2*d[w]/b-t[w]/b**2)
        low = law(lambda w: max(0, 1-b*ratio[w]/2) * accept(w))
        assert expectation(honest, low.__getitem__) >= expectation(honest, accept)-b/2
        assert expectation(d, low.__getitem__) <= expectation(t, accept)/(2*b)
    return d, t


def selective():
    # R always succeeds. S agrees if b=d. Otherwise it departs early,
    # except for a small probability of rejecting on the last bit.
    real = physical(lambda h: F(h[-1] if h else 0))
    assert expectation(real, accept) == 1
    for keep in (F(0), F(1, 256), F(1, 2)):
        sim = defaultdict(F)
        for x, y, z in tapes:
            b = x
            d = z ^ (b & x & y)
            w = (0, b, b, d, d, x, y, z)
            if b == d:
                sim[w] += F(1, 8)
            else:
                sim[1, x^y, 0, z, 0, x, y, z] += (1-keep)/8
                sim[0, b, b, d, 1-d, x, y, z] += keep/8
        s = law(sim.__getitem__)
        assert tv(real, s) == F(1, 2)
        # The first low step gives constant positive weight on A.
        high = normalized(law(lambda w: s[w]*accept(w)))
        values = []
        for target in (s, high):
            m = prefix(target)
            def q(h):
                return posterior(m, h)
            d, t = check(target, q, q, real)
            assert d == target
            values.append(expectation(t, accept))
        assert values == [(1+keep)/4, F(1, 2)]
        print("late rejection", keep, "original success", values[0],
              "after restricting to acceptance", values[1])


def hostile():
    rng = Random(4715)
    largest = 0
    for j in range(24):
        # Include malformed raw views and timeouts. The fallback is
        # a consistent all-zero play. The target may itself put mass
        # on rejected transcripts and have a biased tape distribution.
        raw = [rng.choice(words) for _ in range(128)]
        good = [w if consistent(w) else (0,)*8 for w in raw] + [(0,)*8]*3
        target = law(lambda w: F(good.count(w), len(good)))
        m = prefix(target)
        table = {}
        for h in sorted(m):
            if len(h) in v_slots:
                q = posterior(m, h)
                # A failed posterior returns a fair bit at the last slot.
                if len(h) == 7:
                    q = F(31, 32)*q + F(1, 64)
                size = (1, 2, 8, 32)[j % 4]
                hits = sum(rng.randrange(q.denominator) < q.numerator for _ in range(size))
                table[h] = F(hits, size)
        def prover(h):
            return posterior(m, h)
        def verifier(h):
            return table.get(h, F(1, 2))
        honest = physical(lambda h: F((sum(h)+len(h)+j) % 5, 4))
        d, _ = check(target, prover, verifier, honest)
        largest = max(largest, expectation(d, lambda w: not consistent(w)))
    assert largest > 0
    print("24 independent tables, largest inconsistent mass", largest)


if __name__ == "__main__":
    selective()
    hostile()
