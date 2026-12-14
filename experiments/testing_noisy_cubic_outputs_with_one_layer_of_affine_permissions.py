"""One layer of overlapping permissions. Probability checks use rationals."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, log2, prod
from random import Random

from fair_selector_mass_on_the_cubic_graph import linear, rank, run
from one_guard_readouts_by_binary_group_products import bits
from testing_independent_small_blocks_against_a_noisy_cubic_output import entropy, powers


@lru_cache(None)
def flats(b):
    have = {frozenset([0])}
    for x in range(1, 1 << b):
        have |= {s.union(x ^ v for v in s) for s in have if x not in s}
    return [(sub, len(sub).bit_length()-1) for sub in have]


def pick(xs, w, active, threshold, b):
    # With nonnegative weights it suffices to check the span closures.
    budget = dict(flats(b))
    selected = 0
    mass = 0
    for i in bits(active):
        relevant = [sub for sub in budget if xs[i] in sub]
        if all(budget[sub] >= w[i] for sub in relevant):
            selected |= 1 << i
            mass += w[i]
            for sub in relevant:
                budget[sub] -= w[i]
            if mass >= threshold:
                break
    assert mass < threshold + F(1, 2)
    if mass < threshold:
        assert rank(xs[i] for i in bits(active ^ selected)) <= 2*mass
    # Direct concentration on the selected sum. Coefficients may be zero,
    # repeated, or highly dependent, including circuits with no parallel pair.
    dist = Counter({0: F(1)})
    for i in bits(selected):
        temp = Counter()
        for x, v in dist.items():
            temp[x] += v*(1-w[i])
            temp[x ^ xs[i]] += v*w[i]
        dist = temp
    peak = max(dist.values())
    assert peak <= F(4, 7)**int(mass)
    return selected, mass, peak


def ranks():
    rng = Random(771)
    assert len(flats(4)) == 67
    paths = Counter()
    for j in range(240):
        xs = [rng.randrange(1 << 4) for _ in range(15)]
        weights = [F(rng.randrange(9), 16) for _ in xs]
        group = (1 << len(xs))-1
        for goal in (1, 2, 3, 4):
            keep, w, peak = pick(xs, weights, group, goal, 4)
            paths[goal, w >= goal] += 1
    # At the obstruction the rejected columns have almost twice the
    # selected mass in rank. Two half-weight copies alone would tie.
    cols = [1 << j for j in range(4) for _ in range(3)]
    wts = [F(1, 2), F(1, 4096), F(1, 2)]*4
    keep, w, _ = pick(cols, wts, (1 << 12)-1, 4, 4)
    missed = rank(cols[i] for i in range(12) if keep >> i & 1 == 0)
    assert missed == 4 and w == F(2049, 1024)
    # Weight alone would incorrectly give the small-atom conclusion.
    _, w0, peak = pick([1]*16, [F(1, 2)]*16, 65535, 4, 4)
    assert w0 == 1 and peak == F(1, 2) > F(4, 7)**8
    print('matroid routes', sorted(paths.items()), 'sharp', missed, w, 'repeat peak', peak)


def bitmass(ps, word):
    return prod(p if word >> i & 1 else 1-p for i, p in enumerate(ps))


def table():
    # Four independent earlier flags. Later guards all omit just their own
    # coordinate. The ninth late flag repeats the first direction.
    b, n = 4, 9
    mat = [15 ^ (1 << (i % b)) for i in range(n)]
    assert rank(mat) == 4
    gates = [(g << n, 0) for g in mat] + [(0, 1)]*b
    cube = powers(b)
    xs = [1 << (i % b) for i in range(n)] + [1 << i for i in range(b)]
    cols = [x ^ (cube[x] << b) for x in xs]
    early = [F(3, 4), F(1, 4), F(1, 2), F(3, 4)]
    late = [F(1, 2)]*8 + [F(3, 4)]
    ws = [min(p, 1-p) for p in late]
    obs = Counter()
    data = []
    for a in range(16):
        enabled = run(gates, a << n)[1] % (1 << n)
        sel, mass, peak = pick(xs, ws, enabled, 4, b)
        for c in range(1 << n):
            tape = (a << n) ^ c
            z = run(gates, tape)[0]
            assert z == ((a << n) ^ (enabled & c))
            val = linear(cols, z)
            x, out = val & 15, val >> b
            p = bitmass(early, a) * bitmass(late, c)
            obs[cube[x] ^ out] += p
            data.append((a, c, sel, mass >= 4, x, cube[x] ^ out, p))
        if mass >= 4:
            assert a == 15 and sel == 255 and peak == F(1, 16)
    assert sum(obs.values()) == 1
    # A fixed offset by majority at each error coordinate. No selected
    # word enters either the offset choice or the choice of subset.
    d = sum((1 << j) for j in range(4) if sum(w for e, w in obs.items()
                                                if e >> j & 1) > F(1, 2))
    return [(a, c, sel, high, x, e ^ d, p) for a, c, sel, high, x, e, p in data], cols, d


def verify(trim):
    data, cols, d = table()
    rows = defaultdict(list)
    kept, late_attempts = Counter(), Counter()
    sparse = Counter()
    at = Counter()
    for a, c, sel, high, x, e, p in data:
        # Depend also on raw controls. This may distinguish two disabled fillings.
        w = p if not trim else p * (e.bit_count() <= 2) * F(1+(c & 1), 2)
        late_attempts[c] += p
        if w:
            kept[x] += w
            at[high] += w
            rows[a, c & ~sel if high else c, high].append((c, x, e, w))
            if not high:
                sparse[a, c, x] += w
    assert all(at.values()) and len(at) == 2
    # The sparse computation freezes raw controls. Recompute the changed
    # effective columns on the first layer, including the disabled cases.
    def freeze(c, a):
        v = linear(cols[9:], a)
        for i in bits(c):
            if (a & (15 ^ (1 << (i % 4)))).bit_count() % 2:
                v ^= cols[i]
        return v
    changed = 0
    cube = powers(4)
    for a, c, sel, high, x, e, p in data:
        y = linear([freeze(c, 1 << j) for j in range(4)], a)
        assert (y & 15) == x and ((y >> 4) ^ d ^ cube[x]) == e
        changed += int((linear(cols[9:], a) & 15) != x)
    assert changed > 0
    seen = 0
    collide = mismatch = rate = 0
    candidates = defaultdict(set)
    for (a, c, high), parts in rows.items():
        if not high:
            continue
        total = sum(w for _, _, _, w in parts)
        for j, x, e, w in parts:
            rate += w*e.bit_count()
            for k, x2, f, w2 in parts:
                seen += 1
                delta = linear(cols, j ^ k)
                assert (delta & 15) == x ^ x2
                u = w*w2/total
                if x == x2:
                    collide += u
                else:
                    candidates[delta, e ^ f].add(x)
                mismatch += u*(e ^ f).bit_count()
    # The probability of the dense first-layer alternative under the attempt.
    dense0 = sum(p for a, c, sel, high, x, e, p in data if high)
    assert collide <= dense0*F(1, 16) and max(map(len, candidates.values())) == 2
    r = rate/(4*at[True])
    assert mismatch/(4*at[True]) <= 2*r*(1-r)
    mean = sum(w*e.bit_count() for parts in rows.values() for _, _, e, w in parts)
    p = sum(at.values())
    assert mean/(4*p) < F(1, 2) and collide <= p/4
    assert changed == 5600 and d == 0
    assert (p, mean/(4*p), at[True], seen, collide/at[True], mismatch/(4*at[True])) == (
        (F(4449, 8192), F(308, 1483), F(297, 8192), 61952, F(1, 11), F(36, 121))
        if trim else (1, F(1523, 4096), F(9, 128), 131072, F(1, 16), F(57, 128)))
    print('hidden filter', trim, 'offset', d, 'changed', changed, 'p', p,
          'delta', mean/(4*p), 'H', round(entropy(kept), 6),
          'dense', at[True], 'pairs', seen, 'collide|dense', collide/at[True],
          'mismatch|dense', mismatch/(4*at[True]))
    def marginal(*ii):
        dist = Counter()
        for xyz, w in sparse.items():
            dist[tuple(xyz[i] for i in ii)] += w
        return dist
    def h(*ii):
        return entropy(marginal(*ii))
    ps = at[False]
    iac = h(0)+h(1)-h(0, 1)
    latecost = h(0, 2)-h(0)
    earlycost = h(1, 2)-h(1)
    us = log2(1/ps)
    unext = sum(float(w/ps)*log2(late_attempts[c]/w) for (c,), w in marginal(1).items())
    assert h(2) <= latecost+earlycost+iac+1e-9 and iac <= us+1e-9
    assert unext <= us+1e-9 and (ps/p)*(unext+2) <= log2(1/p)+2+1e-9
    print('sparse H, H|early, H|late, I, log cost, next log cost',
          [round(x, 7) for x in (h(2), latecost, earlycost, iac, us, unext)])


def growing():
    # The all-others map is its own inverse at every even width.
    for b in (4, 6, 8, 80, 256):
        masks = [((1 << b)-1) ^ (1 << i) for i in range(b)]
        assert rank(masks) == b
        assert [linear(masks, row) for row in masks] == [1 << i for i in range(b)]
        if b <= 8:
            counts = Counter(linear(masks, a).bit_count() for a in range(1 << b))
            assert counts == Counter(a.bit_count() for a in range(1 << b))
        # Six identical directions per site at rate 1/4. The pack takes
        # four. The remaining rank equals the number of active sites.
        peak = sum(bitmass([F(1, 4)]*4, word) for word in range(16)
                   if word.bit_count() % 2 == 0)
        assert peak == F(17, 32)
        k = b//2
        if b == 8:
            assert counts[4] == 70
        print('width, active, peak', b, k, float(peak**k))


def approaching_full_rate():
    # Six rare controls per guard. Conditional on the parity of the whole
    # first word one may lose one bit, so subtract one before reporting.
    def h(t):
        return entropy({1: t, 0: 1-t})
    for b in (4, 6, 8, 80, 256, 1 << 16, 1 << 24):
        a = ceil(log2(b))
        flip = F(1, 6*a)
        r = (1-(1-2*flip)**6)/2
        assert r <= 1/a
        lower = h((1-r)/2)-1/b
        conditional = h(r)/2
        if b <= 8:
            full = (1 << b)-1
            mass = Counter()
            cube = powers(b)
            cols = [cube[1 << j] for j in range(b)]
            err = Counter()
            for g in range(1 << b):
                word = g ^ (full if g.bit_count()%2 else 0)
                mask = g
                while True:
                    v = r**mask.bit_count()*(1-r)**(g.bit_count()-mask.bit_count())/(1 << b)
                    x = word ^ mask
                    mass[x] += v
                    err[cube[x] ^ linear(cols, x)] += v
                    if mask == 0:
                        break
                    mask = (mask-1) & g
            assert sum(mass.values()) == 1 and lower <= entropy(mass)/b+1e-10
            # The offset minimizing mean error can be determined by margins.
            means = [sum(v for e, v in err.items() if e >> j & 1) for j in range(b)]
            loss = sum(min(x, 1-x) for x in means)/b
            print('enumerated', b, 'H/b', round(entropy(mass)/b, 7), 'error', float(loss))
        if b >= 256:
            assert b//2 >= 2*a*a
        print('rate floor and conditional', b, round(lower, 7), round(conditional, 7))


if __name__ == '__main__':
    ranks()
    growing()
    verify(False)
    verify(True)
    approaching_full_rate()
