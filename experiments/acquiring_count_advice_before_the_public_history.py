"""Membership acquisition of a count-only message. Exact small prices,
including deficient hashes, abstention, false triggers and empty buckets.
The true count parameter is used to evaluate the policy, never to pick it.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import asin, prod, sin, sqrt
from typing import NamedTuple

from pricing_a_count_message_before_the_verified_public_hash import (
    HashBody, amplified, bucket_law, dyadic, occupancy, parity, parse, public_rows,
    signed, verify,
)

THIN = F(1, 1 << 16)
REPEATS = 48


class Candidate(NamedTuple):
    level: int
    sparse: bool
    width: int
    price: int
    search: int
    probability: F


def schedule(r, d, tau=0):
    """Public indices only. The sparse candidates are disjoint events
    on the common random tape. Draw the others independently.
    """
    assert (1 << d) >= r+2 and d >= 3 and tau >= 0
    h = max(0, r-2*tau)
    arr = []
    for i in range(h):
        s = min(d, max(1, (h-i)//3))
        width = i+s
        exponent = (r-width+1)//2
        price = 1 << ((r-i+1)//2 + 1)
        coin = min(F(1), dyadic(tau+s-exponent))
        arr.append(Candidate(i, i <= h-3*d, width, price, 1 << exponent, THIN*coin))
        assert width <= r and coin*(1 << exponent) <= 1 << (tau+s)
    assert sum(c.probability for c in arr if c.sparse) <= 4*THIN
    return arr


def envelope(delta):
    if delta <= 0:
        return min(F(1), dyadic(5+delta))
    return dyadic(-4*max(0, delta-9))


def probe(r, count, price, cutoff=5, exact=True):
    """Probability of the final detection after all shorter checks fail,
    and expected charged caps before that result, including failures.
    """
    n = 1 << r
    if exact:
        hit = lambda b: amplified(count, n, b)
    else:
        t = asin(sqrt(count/n))
        def hit(b):
            return count/(2*n)+.25-sin(4*b*t)/(8*b*sin(2*t)) if count < n else 1.
    reach, paid = F(1), F(0)
    b = 1
    while b <= price >> cutoff:
        chance = hit(b)
        for _ in range(REPEATS):
            paid += reach*b
            reach *= 1-chance
        b *= 2
    return reach*hit(price), paid+reach*price


def two_scales():
    arr = schedule(72, 12)
    assert arr[0].probability/THIN == F(1, 262144)
    assert arr[6].probability/THIN == F(1, 32768)
    for j in (0, 6, 12):
        for i in (0, 6):
            c = arr[i]
            chosen, payment = probe(72, 1 << j, c.price, exact=False)
            loose, _ = probe(72, 1 << j, c.price, cutoff=7, exact=False)
            if i == j:
                assert .18 < chosen < .19
            if j-i == 6:
                assert 1.60e-5 < chosen < 1.61e-5 and loose > .125
            print(f"j={j} i={i} trigger={c.probability/THIN} "
                  f"unscaled sender={payment*float(c.probability/THIN):.3f} "
                  f"gate={chosen:.9g} scaled={chosen*2**(j-i):.8g} "
                  f"loose={loose*2**(j-i):.8g}")


def costs(r, d, tau, count):
    """Try every funded candidate with fresh queries even after a hit.
    Send an index only for a unique admitted candidate.
    """
    arr = schedule(r, d, tau)
    j = (count-1).bit_length()
    paid, admitted = F(0), {}
    for c in arr:
        hit, cost = probe(r, count, c.price)
        assert hit <= envelope(j-c.level)
        if j == c.level:
            assert hit >= F(1, 512)
        assert cost <= 4*c.price
        admitted[c] = c.probability*hit
        paid += c.probability*cost
    no_sparse = 1-sum(admitted[c] for c in arr if c.sparse)
    letters = {}
    for c in arr:
        other = prod(1-admitted[t] for t in arr if t != c and not t.sparse)
        letters[c] = (1 if c.sparse else no_sparse)*admitted[c]*other
        assert admitted[c]/2 <= letters[c] <= admitted[c]
    assert sum(letters.values()) <= 1
    return paid, letters


@cache
def pay_at_width(r, d, count, per_cap):
    """The receiver's attempt always pays the full cap for this test.
    Count force separately from any verified hit. Empty buckets also pay.
    """
    result = Counter()
    for m, y, mass in bucket_law(1 << d, r):
        for x, p, forced in occupancy(r, y, count):
            weight = mass*p
            result[m, "ordinary"] += weight
            result[m, "forced"] += weight*forced
            result[m, "score"] += weight*forced*amplified(x, y, per_cap)
            if not x:
                result[m, "dead"] += weight
    return result


def exact_prices(r, d, tau, count):
    T = 1 << tau
    paid, letters = costs(r, d, tau, count)
    fallback = pay_at_width(r, d, count, T)
    p = sum(fallback[m, "forced"] for m in range(1 << d))
    score = sum(fallback[m, "score"] for m in range(1 << d))/2
    ordinary, forced = F(T, 2), T*p/2
    rejects = wrong = good = 0
    j = (count-1).bit_length()
    for c, weight in letters.items():
        bank = pay_at_width(r, d, count, c.search)
        money = weight*c.search/2
        ordinary += money*bank[c.width, "ordinary"]
        forced += money*bank[c.width, "forced"]
        rejects += money*bank[c.width, "dead"]
        score += weight*bank[c.width, "score"]/2
        if c.level != j:
            wrong += money*bank[c.width, "forced"]
        else:
            good += weight*bank[c.width, "score"]/2
    assert ordinary <= T and forced <= p*T and 0 < score <= p
    if r > 2*tau+1:
        assert rejects > 0 and wrong > 0
    if j < r-2*tau:
        assert good > 0
    print(f"exact R={r} M={count} T={T} sender={float(paid):.7f} "
          f"ordinary={float(ordinary):.10f} forced={float(forced/p):.10f} "
          f"wrong={float(wrong/p):.8g} dead={float(rejects):.8g} "
          f"score={float(score/p):.9f} matched={float(good/p):.7g}")


def packing():
    # Verify the column and row prices even for non-integer log counts
    # and compare the small, transition-only and many-sparse regimes.
    assert F(7, 8)**REPEATS < F(1, 256)
    for r, d, tau in ((12, 4, 3), (14, 4, 0), (72, 12, 0), (240, 8, 18),
                      (254, 8, 0), (32, 6, 12), (48, 6, 15)):
        arr = schedule(r, d, tau)
        h = r-2*tau
        bound = min(2**(r/2), 2**(tau+1.5*d))*(1+max(0, h-3*d))
        total = sum(c.probability*c.price/THIN for c in arr)
        assert bound/4 <= total <= bound*32
        for j in range(r+1):
            assert sum(envelope(j-c.level) for c in arr) <= 17
            loss = sum(envelope(j-c.level)*dyadic(j-c.level) for c in arr)
            assert loss <= 1100 and loss*THIN*F(32, 3) < F(1, 4)
        print(f"packing R={r} d={d} T={1<<tau} "
              f"sparse={sum(c.sparse for c in arr)} price ratio={float(total)/bound:.4f}")


def reaches():
    # Direct rational Hardy price against an arbitrary stopping law.
    # c_t denotes the empty probability of reaching t.
    top = 1 << 14
    for name, root in (
            ("flat", lambda t: F(1)),
            ("cliff", lambda t: F(t <= 513)),
            ("tail", lambda t: dyadic(-(t.bit_length()//2))),
            ("rare", lambda t: F(1, 13*t))):
        a = [root(t) for t in range(1, top+1)]
        caps = [1 << i for i in range(0, 15, 2)]
        first = sum(g*a[g-1]**2 for g in caps)
        second = sum(sum(a[:g])**2/g for g in caps)
        total = sum(v**2 for v in a)
        assert first <= 2*total and second <= 4*total
        print("reach", name, float(first/total), float(second/total))


def locations():
    # One fixed global gathering arm, used with probability 1/2 for
    # N=256, C=8, q=16. Only this comparison sends actual addresses.
    for count in range(1, 9):
        hit = amplified(count, 256, 16)
        assert hit >= F(1, 8)
        assert count * (1-hit/count)**256 < F(1, 2)
        # Given that all positions were found, any forced history
        # has an answer verifiable in one final call.
    print("location comparison: eight counts, admission 1/2, coverage > 1/2")


def sites():
    n = 12
    blank = HashBody(n, ())
    suffix = [(-j, a, b) for j in range(4, n+1) for a in (1, -1) for b in (2, -2)]
    for truth in [(1,), (1, 2), (1, 2, 4)]:
        p = HashBody(n, tuple(signed(truth)+suffix))
        # The source truth table is read from the old-name slots.
        seen = Counter()
        for pin, polarity in product((0, 1), repeat=2):
            cols = tuple((2 << i)+(1-pin)*(i == 0) for i in range(4))
            hist = p.history(4, 4, cols+(0,)*(p.q-5), 7, polarity)
            arms = public_rows(p, None, hist)
            groups, tests, data, mask = parse(blank, arms)
            assert set(groups) == {(1, 2, a) for a in range(3, n+1)}
            assert all(groups[1, 2, a] == set(range(4)) for a in range(4, n+1))
            words = sorted(groups[1, 2, 3])
            assert words == list(truth)
            accepted = [x for x in words if not any(parity((2*x+1)&row) for row in tests)]
            if not accepted:
                seen["dead"] += 1
                continue
            x, = accepted
            b = data[-1] ^ parity(mask & blank.field.tag(x, blank.t))
            full = blank.complete(data, b, [x])
            assert verify(p, hist, b, arms[b], full)
            assert not verify(p, hist, 1-b, arms[1-b], full)
            seen[b] += 1
        assert seen == Counter({"dead": 2, 0: 1, 1: 1})
        print("signed", n, truth, p.n, len(p.base), seen)


if __name__ == "__main__":
    two_scales()
    packing()
    reaches()
    locations()
    for M in (1, 2, 3, 4, 5, 8):
        exact_prices(8, 4, 0, M)
    for M in (1, 2, 3):
        exact_prices(14, 4, 0, M)
    sites()
