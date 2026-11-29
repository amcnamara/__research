"""Literal affine means, fundamental error circuits and optimized ordinary loss on cut chords."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from high_girth_tables_for_balanced_pivot_sources import optimal_word
from interpolating_a_basis_of_the_original_pivot_parities import (
    basis_word, bridge_rows, form_basis, odd_target, round_affine,
)
from signed_population_classes_on_robust_row_inputs import loss


def small_affine():
    rng = Random(47669)
    tests = 0
    for _ in range(48):
        names = list(range(1,7))
        rows = [tuple(v*rng.choice((-1,1)) for v in rng.sample(names,3)) for j in range(15)]
        names,masks,basis,reps = form_basis(rows)
        n = len(names)
        for e,r in enumerate(reps):
            check = 0
            for j,b in enumerate(basis):
                if r >> j & 1:
                    check ^= masks[b]
            assert check==masks[e]
        for pattern in range(min(8,1 << len(basis))):
            equations = [(masks[e],pattern >> j & 1) for j,e in enumerate(basis)]
            totals = [loss(rows,dict(zip(names,((x>>i)&1 for i in range(n)))))
                      for x in range(1 << n) if all((x&m).bit_count()%2==b for m,b in equations)]
            word,expected = round_affine(rows,names,equations)
            assert expected==F(sum(totals),len(totals)) and loss(rows,word)<=expected
            tests += len(totals)
    return tests


def actual_syndromes():
    checks = 0
    for t,d in ((2,2),(3,2),(5,4)):
        rows,pivots,base,edges = bridge_rows(t,d,91+t)
        rest = sorted(set(range(len(rows)))-set(base))
        ans = basis_word(rows,pivots,base+rest)
        assert ans.basis==base and len(base)==len(edges)+29*(2*t-1)
        assert ans.odd_errors==15*(d*t-1)
        assert ans.affine_mean==F(ans.odd_errors,4)
        assert ans.failures==loss(rows,ans.word)<=ans.affine_mean
        zero = {abs(v):0 for row in rows for v in row}
        assert loss(rows,zero)==0 and sum(map(odd_target,rows))==15
        assert ans.odd_errors<=sum(ans.loads[i] for i,row in enumerate(rows) if odd_target(row))
        checks += len(rows)
    return checks


def chord_scores():
    means = []
    assignments = 0
    for k in (7,8):
        # Independent first-exterior sign choices on both active sets of k rows.
        total = sum(min(a,b)*comb(k,a)*comb(k,b) for a,b in product(range(k+1),repeat=2))
        means.append(F(total,4**k))
        assignments += 4**k
    exact = sum(means)/2
    assert exact==F(48999,16384)
    d = 16384
    assert (exact-F(1,8))*(d-1) > F(45,16)*(d+2)
    # Test the two active sets against literal rows for random affine gauges.
    rng = Random(450079)
    t = 16
    rows,pivots,base,edges = bridge_rows(t,t,4467)
    for i in range(len(edges)):
        if i<2*t-1:
            continue
        u,v = edges[i]
        for _ in range(2):
            phases = [rng.randrange(2) for j in range(30)]
            phases[0]=0
            g,h = rng.randrange(2),rng.randrange(2)
            ext = {}
            star = rows[30*i:30*i+30]
            initial = g^h
            counts = [0,0]
            scores = [0,0]
            for j,(p,a,b) in enumerate(star):
                ext[abs(a)] = g^phases[j]
                ext[abs(b)] = h^phases[j]^int(1<=j<=15)
                for flip in (0,1):
                    pivot = initial^flip
                    if pivot==int(p<0) and (1<=j<=15)!=bool(flip):
                        counts[flip] += 1
                        scores[flip] += int(ext[abs(a)]==int(a<0))
            assert counts[0]==counts[1] and counts[0] in (7,8)
            assert min(scores)==loss(star,optimal_word(star,ext))
            assignments += 1
    return assignments,exact


def literal_bridge_failure():
    side = 48
    rows,pivots,base,edges = bridge_rows(side,side,6827)
    exterior = {1+30*u+j:int(u>=side and 1<=j<=15)
                for u in range(2*side) for j in range(30)}
    interpolation = exterior | dict.fromkeys(pivots,0)
    assert all(sum(interpolation[abs(v)]^(v<0) for v in rows[i])%2 for i in base)
    best = optimal_word(rows,exterior)
    failed = loss(rows,best)
    assert 32*failed >= 3*len(rows)
    assert (len(rows),failed)==(71940,6886)
    return len(rows),failed


if __name__=="__main__":
    print("literal affine words",small_affine())
    print("original basis row controls",actual_syndromes())
    print("optimized chord outcomes and exact mean",chord_scores())
    print("literal bridge with its pivots reoptimized",literal_bridge_failure())
