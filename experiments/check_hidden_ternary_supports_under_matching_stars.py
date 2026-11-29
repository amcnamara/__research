"""Exhaustive Fourier, cut, tree and size controls for the hidden-support obstruction."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, prod
from random import Random

from hidden_ternary_supports_under_matching_stars import (
    cut_correlation, discrepancy_word, expected_cut_score, full_expectation,
    full_matching_bound, full_witness, hidden_witness, joint_majorities, majority_correlation,
    planted_matchings, sign, supported_stars, ternary_law,
)


def coefficients():
    scores = 0
    for k in range(1,7):
        pairs = tuple((2*i,2*i+1) for i in range(k))
        all_pairs = tuple(combinations(range(2*k),2))
        totals = [0]*len(all_pairs)
        for x in product((-1,1),repeat=2*k):
            g = sign(sum(x[a]*x[b] for a,b in pairs))
            for j,(a,b) in enumerate(all_pairs):
                totals[j] += g*x[a]*x[b]
        for (a,b),total in zip(all_pairs,totals):
            assert F(total,4**k)==(majority_correlation(k) if (a,b) in pairs else 0)
        scores += len(all_pairs)*4**k
    for k in range(1,61):
        assert cut_correlation(k)==sum(F(comb(k-1,j),2**k)*majority_correlation(j+1) for j in range(k))
        assert F(10,100)<cut_correlation(30)<F(103,1000)
    for k in range(1,5):
        star = {20:[(2*i,2*i+1,F((-1)**i*(i+1),10)) for i in range(k)]}
        for pins in ({},{0:1},{0:1,2:0} if k>=2 else {1:0}):
            unknown = sorted(set(range(2*k))-pins.keys())
            total = 0
            for bits in product((0,1),repeat=len(unknown)):
                colors = pins|dict(zip(unknown,bits))
                cut = [abs(w) for a,b,w in star[20] if colors[a]!=colors[b]]
                total += majority_correlation(len(cut))*sum(cut) if cut else 0
            assert expected_cut_score(star,pins)==F(total,1 << len(unknown))
    return scores


def local_trees():
    rng = Random(118345)
    assignments = 0
    for h in range(1,4):
        for _ in range(48):
            groups = []
            for j in range(h):
                sites = rng.sample(range(8),2*rng.randrange(1,5))
                groups.append([(*sorted((a,b)),rng.choice((-1,1))) for a,b in zip(sites[::2],sites[1::2])])
            pins = {v:rng.choice((-1,1)) for v in rng.sample(range(8),rng.randrange(6))}
            sites = sorted({v for g in groups for a,b,_ in g for v in (a,b)}-pins.keys())
            total = 0
            for bits in product((-1,1),repeat=len(sites)):
                word = pins|dict(zip(sites,bits))
                total += prod(sign(sum(w*word[a]*word[b] for a,b,w in g)) for g in groups)
                assignments += 1
            assert joint_majorities(groups,pins)==F(total,1 << len(sites))
    return assignments


def witness_controls():
    rng = Random(1673167)
    names = tuple(range(8))
    pivots = (5,6,7)
    rows = tuple(combinations(names,3))
    counted = 0
    bipartite = 0
    for _ in range(12):
        stars = {}
        for p in pivots:
            a,b,c,d = rng.sample(range(5),4)
            stars[p] = [(a,b),(c,d)]
        host = ternary_law([tuple(sorted((p,a,b))) for p in pivots for a,b in stars[p]]+rng.choices(rows,k=13))
        reference = ternary_law(rng.sample(rows,15))
        weights,matches = supported_stars(host,reference,stars)
        samples = []
        for bits in product((-1,1),repeat=5):
            x = dict(zip(range(5),bits))
            for p in pivots:
                x[p] = sign(sum(sign(w)*x[a]*x[b] for a,b,w in matches[p]))
            samples.append(discrepancy_word(weights,x))
        exact = sum(samples)/32
        assert full_expectation(weights,matches,{})==exact
        full = full_matching_bound(host,reference,stars)
        if full is not None:
            assert full==exact
            bipartite += 1
        for fn in (hidden_witness,full_witness):
            word,got,bound = fn(host,reference,stars)
            assert set(word.values()) <= {-1,1} and got==discrepancy_word(weights,word)>=bound
            if fn==full_witness:
                assert bound==exact
        counted += 1 << len(names)
    triangle = {3:[(0,1)],4:[(1,2)],5:[(0,2)]}
    h = ternary_law([(p,*s[0]) for p,s in triangle.items()])
    r = ternary_law([(3,4,5)])
    assert full_matching_bound(h,r,triangle) is None
    assert full_witness(h,r,triangle)[2]==0 and hidden_witness(h,r,triangle)[2]==F(1,2)
    return counted, bipartite


def density_controls():
    rng = Random(2142031)
    masks = moments = 0
    for n in range(5,9):
        all_rows = tuple(combinations(range(n),3))
        for _ in range(7):
            h = ternary_law(rng.choices(all_rows,k=3*n))
            r = ternary_law(rng.sample(all_rows,2*n))
            delta = {e:h.get(e,0)-r.get(e,0) for e in all_rows}
            words = list(product((-1,1),repeat=n))
            beta = max(discrepancy_word(delta,w) for w in words)
            sums = [sum(delta[e]**2 for e in all_rows if v in e) for v in range(n)]
            def upper_root(x):
                t = isqrt((x.numerator << 60)//x.denominator)
                return F(t+int(t*t*x.denominator<x.numerator << 60),1 << 30)
            assert F(2,81)*sum(upper_root(x) for x in sums) <= beta
            for w in words:
                avoid = sum(d for e,d in delta.items() if all(w[v]>0 for v in e))
                assert abs(avoid)<=beta
                masks += 1
    for _ in range(30):
        matrix = [[rng.randrange(-3,4) for _ in range(3)] for _ in range(3)]
        values = [sum(x[i]*a*y[j] for i,row in enumerate(matrix) for j,a in enumerate(row))
                  for x in product((-1,1),repeat=3) for y in product((-1,1),repeat=3)]
        v = sum(a*a for row in matrix for a in row)
        assert sum(x*x for x in values)==64*v and sum(x**4 for x in values)<=64*9*v*v
        assert 9*sum(map(abs,values))**2 >= len(values)**2*v
        moments += len(values)
    return masks,moments


def thirty():
    k = 30
    p = 60
    pairs = [(2*i,2*i+1) for i in range(k)]
    star = {p:pairs}
    h = ternary_law([(p,a,b) for a,b in pairs])
    r = ternary_law([(p,2*i+1,(2*i+2)%(2*k)) for i in range(k)])
    cut = hidden_witness(h,r,star)
    full = full_witness(h,r,star)
    assert cut[2]==cut_correlation(k) and full[2]==full_matching_bound(h,r,star)==majority_correlation(k)
    layers = planted_matchings(61,k)
    incidences = [tuple(sorted(pair)) for layer in layers for e in layer for pair in combinations(e,2)]
    assert len(set(incidences))==len(incidences)
    for layer in layers:
        assert len({v for e in layer for v in e})==183
    return len(incidences),cut[1:],full[1:]


if __name__=="__main__":
    print("literal matching pair tests",coefficients())
    print("tree and cycle integrations",local_trees())
    print("host word controls and locally bipartite examples",witness_controls())
    print("mask and bilinear fourth-moment controls",density_controls())
    print("thirty-row pair incidences and actual signed scores",thirty())
