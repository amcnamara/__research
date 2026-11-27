"""Matching-minimum star syndromes, physical inference gadgets and odds calibration."""

from fractions import Fraction as F
from itertools import product
from math import prod

from uniform_star_square_noise import Braid, local_table, physical

K, ETA, RHO = F(17, 8), F(17, 32), F(1, 2)
LAMBDA = (1+RHO**2)/(ETA**2+RHO**2)


def field_leaf(braid, site, leaf, favor):
    # Discourage the opposite value. The two selected logical rows must be identical.
    other = braid.event(site, leaf, 1-favor)
    assert braid.event(site, leaf, 1-favor) == other
    return (1-favor) ^ other


def perfect_word(braid, word):
    at = list(word)
    interior = 0
    exterior = 0
    for i, j, h in braid.events:
        ports = (at[i], at[j], at[i]^h, at[j]^h)
        valid = [rim for rim in product(range(2), repeat=4)
                 if sum(rim)%2 == h and all(ports[l]+rim[l]+rim[l-1] == 1 for l in range(4))]
        assert valid
        interior += sum(valid[0])
        exterior += at[i]+at[j]
        at[i] ^= h
        at[j] ^= h
    assert at == list(word)
    assert interior+exterior == 2*len(braid.events)


def physical_implication():
    # Two data tracks x,y, hubs l,r, bracket spectators on tracks 4,5 and two leaves.
    braid = Braid(8)
    primary = [(0, 1, 4), (0, 2, 4), (1, 3, 5)]
    witness = [0]*8
    for i, j, a in primary:
        if braid.admissible(i, j) != 0:
            witness[a] = braid.admissible(i, a)
        braid.interaction(i, j, 0, a)
    witness[6] = field_leaf(braid, 2, 6, 0)
    witness[7] = field_leaf(braid, 3, 7, 1)
    perfect_word(braid, witness)
    weights = {}
    minima = {}
    for bits in product(range(2), repeat=8):
        w, d = physical(braid, bits, local_table())
        key = bits[:4]
        weights[key] = weights.get(key, 0)+w
        minima[key] = min(d, minima.get(key, d))
    common = set()
    for (x, y, l, r), w in weights.items():
        score = int(x == y)+int(x == l)+int(y == r)
        common.add(F(w)/(K**score * LAMBDA**(int(l == 0)+int(r == 1))))
        assert minima[x, y, l, r] == 2*len(braid.events)+2*(3-score)
    assert len(common) == 1
    assert all(weights[x,y,0,1] * K**(2*int(x == 1 and y == 0)) == weights[0,0,0,1]
               for x,y in product(range(2), repeat=2))
    return len(braid.events), 2*len(braid.events)


def order_law(n, arcs, r, h):
    counts = {}
    defect = 0
    for word in product(range(2), repeat=n):
        fails = sum(word[a] > word[b] for a,b in arcs)
        for l, u in product(range(2), repeat=2):
            score = sum(int(word[a] == word[b])+int(word[a] == l)+int(word[b] == u) for a,b in arcs)
            w = K**(r*score) * LAMBDA**(h*(int(l==0)+int(u==1)))
            defect += w * int(fails > 0 or l != 0 or u != 1)
            counts[word] = counts.get(word, 0)+w
    total = sum(counts.values())
    return {w: a/total for w,a in counts.items()}, defect/total


def odds_control():
    n, arcs = 4, [(0, 2), (0, 3), (1, 3)]
    law, defect = order_law(n, arcs, 7, 160)
    allowed = [w for w in law if all(w[a] <= w[b] for a,b in arcs)]
    tv = sum(abs(law[w] - F(w in allowed, len(allowed))) for w in law)/2
    assert tv <= defect < F(1, 1000)
    marg = sum(v for w,v in law.items() if w[0] == 0)
    truth = F(sum(w[0] == 0 for w in allowed), len(allowed))
    assert abs(truth-marg) <= tv
    # Tie k copies at the readout; a fixed-precision (1/4) oracle must distinguish
    # both sides of a threshold even after a one-leaf rounding error.
    for x, threshold in [(F(2, 5), F(1, 2)), (F(3, 5), F(1, 2)),
                         (F(21, 40), F(11, 20)), (F(23, 40), F(11, 20))]:
        k = 100
        target_odds = (threshold/(1-threshold))**k
        j = 0
        while LAMBDA**j < target_odds:
            j += 1
        while LAMBDA**(j-1) >= target_odds:
            j -= 1
        adjusted = (x/(1-x))**k / LAMBDA**j
        amplified = adjusted/(1+adjusted)
        assert amplified > F(3, 4) if x > threshold else amplified < F(1, 4)
    for length in range(1, 8):
        unaries = [F(1), LAMBDA]
        for _ in range(length):
            p, q = unaries
            unaries = [K*p+q, p+K*q]
        v = (LAMBDA-1)/(LAMBDA+1)*((K-1)/(K+1))**length
        assert unaries[1]/unaries[0] == (1+v)/(1-v)
    # Telescoping omission marginals recover #IS using exactly the downwards-closed law.
    subsets = [s for s in range(1<<n) if all(s&(1<<a) == 0 or s&(1<<b) == 0 for a,b in arcs)]
    omission = []
    for i in range(n):
        nxt = [s for s in subsets if not s & (1<<i)]
        omission.append(F(len(nxt), len(subsets)))
        assert omission[-1] >= F(1, 2)
        subsets = nxt
    assert 1/prod(omission) == len(allowed)
    return len(allowed), truth, float(tv)


if __name__ == "__main__":
    assert LAMBDA == F(256, 109)
    print("physical squares and perfect minimum weight", *physical_implication())
    print("implication words, exact omission marginal, TV error", *odds_control())
