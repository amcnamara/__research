"""Exact preparation and both receiver clocks. Only the marked locations
and the received affine space are consulted in the search laws.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod

from acquiring_count_advice_before_the_public_history import (
    THIN, HashBody, bucket_law, dyadic, envelope, occupancy, parity, parse,
    pay_at_width, public_rows, schedule, signed, verify,
)


def changeover(r, d, tau):
    h = r-2*tau
    assert h > 0
    return min(d, h//4), min(dyadic(d-(h+1)//2), dyadic(-((h+3)//4)))


def price(r, d, tau, count, locations):
    """Classical sampling with replacement, transfer only a unique
    admission on the count arm. Location arm sends first hit if any.
    Charge the full number of trials even if a word was found early.
    """
    n = 1 << r
    q = 1 << d
    T = 1 << tau
    change, rate = changeover(r, d, tau)
    base = pay_at_width(r, d, count, T)
    j = (count-1).bit_length()
    p = sum(base[m, "forced"] for m in range(q))
    hit, prep = {}, F(0)
    for c in schedule(r, d, tau):
        if locations and c.level <= change:
            continue
        cap = n >> c.level
        admit = F(count*cap, n)*F(n-count, n)**(cap-1)
        assert admit <= envelope(j-c.level)
        if c.level == j:
            assert admit >= F(1, 8)
        prep += c.probability*cap
        hit[c] = c.probability*admit
    no_sparse = 1-sum(hit[c] for c in hit if c.sparse)
    ordinary, forced = F(T, 2), T*p/2
    score = sum(base[m, "score"] for m in range(q))/2
    useful = wrong = dead = F(0)
    for c in hit:
        alone = prod(1-hit[k] for k in hit if k != c and not k.sparse)
        prize = (1 if c.sparse else no_sparse)*hit[c]*alone
        assert hit[c]/2 <= prize <= hit[c]
        bank = pay_at_width(r, d, count, c.search)
        money = prize*c.search/2
        ordinary += money*bank[c.width, "ordinary"]
        forced += money*bank[c.width, "forced"]
        dead += money*bank[c.width, "dead"]
        score += prize*bank[c.width, "score"]/2
        if c.level != j:
            wrong += money*bank[c.width, "forced"]
        else:
            useful = prize*bank[c.width, "score"]/2
    assert ordinary <= T and forced <= T*p
    if j < r-2*tau and (not locations or j > change):
        assert useful > 0
    if locations:
        cap = int(rate*n)
        assert cap == rate*n
        sent = 1-F(n-count, n)**cap
        # First found mark is uniform on the true set. Given X true
        # survivors it survives with probability X/M. We verify even
        # when the known word is outside the received bucket.
        overlap = sum(mass*w*f*x/count for m, y, mass in bucket_law(q, r)
                      for x, w, f in occupancy(r, y, count))
        score = (score+sent*overlap)/2
        ordinary, forced = (ordinary+sent)/2, (forced+sent*p)/2
        prep = (prep+cap)/2
        if j <= change:
            assert sent >= rate*count/2
            assert sent*overlap >= p*rate/4096
    assert ordinary <= T and forced <= p*T and 0 < score <= p
    return prep, ordinary, forced/p, score/p, wrong/p, dead


def prices():
    totals = Counter()
    peak = [F(0), F(0)]
    for r, tau, top in [(8, 0, 8), (8, 1, 8), (12, 0, 12), (14, 0, 15)]:
        for locations in (False, True):
            for count in range(1, top+1):
                prep, a, b, score, wrong, dead = price(r, 4, tau, count, locations)
                peak[0] = max(peak[0], a/(1 << tau))
                peak[1] = max(peak[1], b/(1 << tau))
                totals[locations] += 1
                assert wrong and dead
                if count in (top, 1):
                    print("price", r, tau, count, "address" if locations else "count",
                          *(round(float(z), 9) for z in (prep, a, b, score)))
    print("both clocks", totals, "peak/T", *map(float, peak))
    for r, d, tau in ((72, 12, 0), (48, 12, 0), (28, 12, 0), (88, 8, 0),
                      (113, 9, 14), (179, 9, 77)):
        j, rate = changeover(r, d, tau)
        h = r-2*tau
        arr = schedule(r, d, tau)
        w = [c.probability/THIN*dyadic(-c.level) for c in arr]
        assert rate <= w[j]*2 and w[j] <= rate*4
        assert w[0] <= sum(w) <= 6*w[0]
        assert sum(w[j+1:]) <= 12*rate
        print("crossing", r, d, tau, j, "rates", w[0], w[j], rate)


def all_buckets():
    # Literal affine histories on four raw names including dependent,
    # inconsistent, repeated and unused affine rows.
    all_words = (1 << 16)-1
    rows = [sum(1 << x for x in range(16) if not parity((2*x+1)&a))
            for a in range(32)]
    layer = Counter({all_words: 1})
    total = Counter()
    for m in range(8):
        for z, w in layer.items():
            total[z] += (9 if m == 0 else 1)*w*32**(7-m)
        nxt = Counter()
        for z, w in layer.items():
            for a in rows:
                nxt[z & a] += w
        layer = nxt
    assert sum(total.values()) == 16*32**7
    return total


def adaptive(s):
    """The second probe is chosen from the actual first answer.
    After the first hit, seek an affine dependency on known sites.
    Return early on the negative path.
    """
    order = [0]
    order.append(1 if s & 1 else 2)
    if s & (1 << order[-1]):
        order.append(3)
        order.append(order[1] ^ 3)
    elif s & 1:
        order.append(4)
    assert len(order) == len(set(order))
    return tuple((x, (s>>x)&1) for x in order)


def transcripts():
    weights = all_buckets()
    groups = Counter()
    forces = Counter()
    quads = Counter()
    varying = 0
    for words in combinations(range(16), 5):
        s = sum(1 << x for x in words)
        dquad = sum(a^b^c^d == 0 for a, b, c, d in combinations(words, 4))
        quads[dquad] += 1
        record = adaptive(s)
        groups[record] += 1
        seen = sum(v << x for x, v in record)
        values = [0]*5
        for bucket, weight in weights.items():
            survivors = bucket & s
            k = survivors.bit_count()
            if k:
                # Every subset of five tags is linearly independent.
                mass = weight << (5-k)
                forces["all"] += mass
                if survivors & seen:
                    forces["known"] += mass
                elif (bucket & ~sum(1 << x for x, _ in record)).bit_count()*4 < bucket.bit_count():
                    forces["small"] += mass
                elif seen:
                    forces["positive"] += mass
                else:
                    forces["zero"] += mass
                for j, x in enumerate(words):
                    if (survivors >> x)&1:
                        values[j] += mass
        if max(values) != min(values):
            assert dquad
            varying += 1
    for record, frequency in groups.items():
        assert frequency == comb(16-len(record), 5-sum(v for _, v in record))
    assert varying and varying == quads[1]
    assert forces["all"] == sum(forces[k] for k in ("known", "small", "positive", "zero"))
    assert all(forces[k] for k in ("known", "positive", "zero"))
    print("adaptive", len(weights), len(groups), quads, "unequal", varying,
          {k: round(v/forces["all"], 8) for k, v in forces.items()})


def small_unseen():
    # Rank two on 32 addresses, with seven known negatives in one
    # affine eight-set. Conditional on force at a singleton there is
    # just one possible witness. The uncut inverse-size rule fails.
    unseen = set(range(7, 32))
    bucket = {x for x in range(32)
              if not any(parity(2*x & a) for a in (16, 32))}
    assert len(bucket) == 8 and unseen & bucket == {7}
    assert 4*len(bucket & unseen) < len(bucket)
    # Enumerate the two actual rows to price the omitted cases.
    positive = small = forced = 0
    for a in range(64):
        for b in range(64):
            if not a >> 1 or not b >> 1 or a >> 1 == b >> 1:
                continue
            z = {x for x in unseen if not parity((2*x+1) & a)
                 and not parity((2*x+1) & b)}
            positive += 1
            forced += len(z)
            if len(z) < 2:
                small += len(z)
    assert positive == 31*30*4 and forced*4 == 25*positive and small == 6
    print("small omitted", small, "of", forced, "rank-two singleton pairs")


def named():
    blank = HashBody(4, ())
    tail = [(-4, a, b) for a in (1, -1) for b in (2, -2)]
    for truth in ((0, 1, 2, 3), (0, 1, 2, 4)):
        p = HashBody(4, tuple(signed(truth)+tail))
        sent = next(x for x in [7, 6, 3, 4] if x in truth)
        assert sent == truth[-1]
        seen = Counter()
        for target in (sent, 0, 7):
            active = tuple(2*(1 << i) + ((target>>i)&1) for i in range(4))
            for polarity in (0, 1):
                hist = p.history(4, 4, active+(0,)*(p.q-5), 7, polarity)
                arms = public_rows(p, None, hist)
                groups, tests, data, mask = parse(blank, arms)
                assert groups[1, 2, 4] == set(range(4))
                assert groups[1, 2, 3] == set(truth)
                accepted = [x for x in groups[1, 2, 3]
                            if not any(parity((2*x+1)&row) for row in tests)]
                if not accepted:
                    seen["dead"] += 1
                    continue
                x, = accepted
                if x != sent:
                    seen["miss"] += 1
                b = data[-1] ^ parity(mask & blank.field.tag(x, blank.t))
                full = blank.complete(data, b, [x])
                assert verify(p, hist, b, arms[b], full)
                assert not verify(p, hist, 1-b, arms[1-b], full)
                seen[b] += 1
        assert seen == Counter({"dead": 2, "miss": 2, 0: 2, 1: 2})
        print("signed", truth, p.n, len(p.base), sent, seen)


if __name__ == "__main__":
    prices()
    transcripts()
    small_unseen()
    named()
