"""Verify the sharp fixed-marginal price and a public readout with equal YES and NO scores."""

from collections import Counter
from fractions import Fraction as F
from itertools import product

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_seven_linear_filters_after_three_copy_erasures import noisy_right_word
from decoding_erased_three_and_five_label_sat_answers import omitted_rows
from expanding_the_clause_walk_by_rewiring_unused_helpers import rewire_numbered_print
from public_two_copy_lists_for_gap_sat import from_sat, lift_sat, near_word_from_regular_print
from repairing_disagreement_of_short_sat_lists import incidence_disagreements
from three_atom_responses_around_an_old_sat_word import (
    aligned_reply, full_error_against_word, shared_test_on_disjoint_failures,
)

POSITIVE = ((1,2,-3),(4,-5,6),(-7,8,9),(3,5,8),(-2,7,-6),(-4,9,1),(-8,5,-3),(7,-2,4),
            (9,-6,-1),(4,1,3),(-5,9,-7),(6,2,8),(-7,3,-8),(-4,5,-6),(2,1,-9))


def plane_prices():
    # Each ranked embedding of the two-bit index gives a ternary triple of its coordinate forms.
    histograms=Counter()
    for cols in product(range(4),repeat=3):
        if len(set(cols)-{0})>=2:
            histograms[tuple(cols.count(i) for i in range(4))]+=1
    checked=0
    for s in (1,2,3):
        attained=False
        bound=2*2**s-1
        for hs in product(histograms,repeat=s):
            zeros=1
            for h in hs:
                zeros*=h[0]
            good=-2*zeros
            for color in (1,2,3):
                n=1
                for h in hs:
                    n*=h[0]+h[color]
                good+=n
            assert good<=bound
            attained|=good==bound
            checked+=1
        assert attained
    # Compare actual local three-atom full projections, without the rank formula.
    seen=0
    for s in (1,2,3):
        clauses=[(1,2,3)]*s
        labels=aligned_reply(clauses,{1:0,2:0,3:0},tuple(range(s)))
        for offsets in product(range(3),repeat=s):
            parity=0
            for y in labels:
                mask=sum(((y>>(3*j+i))&1)<<j for j,i in enumerate(offsets))
                parity^=1<<mask
            assert (parity!=1)==(0 in offsets and 1 in offsets)
            seen+=1
    return sum(histograms.values()),checked,seen


def distribution():
    checks=0
    for d in range(1,10):
        for n in (3*d,20*d,80*d):
            r=F(1,n)
            for u in range(1,9):
                law=shared_test_on_disjoint_failures(r,u,d)
                assert 0<=law<=2*full_error_against_word(r,u)
                if d==5 and u==3:
                    assert law==F(32,25)*r*r-F(176,375)*r**3
                checks+=1
    # An exact full clause roster, with one false primary and every name at degree five.
    old=[(-1,-2,-3)]*4+[(1,2,3)]
    w={1:0,2:0,3:0}
    replies={q:aligned_reply(old,w,q) for q in product(range(5),repeat=3)}
    d=incidence_disagreements(old,replies)
    assert d[0,1,2]==shared_test_on_disjoint_failures(F(1,5),3,5)
    for axes in d:
        assert d[axes]==shared_test_on_disjoint_failures(F(1,5),len(axes),5)
    return checks,len(replies),d[0,1,2]


def opposite_sources():
    results=[]
    for source in (POSITIVE,contradictory_source()):
        assert set(Counter(abs(v) for row in source for v in row).values())=={5}
        kernel=from_sat(source)
        old=rewire_numbered_print(kernel.rows,to_expander=True)
        x=near_word_from_regular_print(rewire_numbered_print(old,to_expander=False))
        wrong=omitted_rows(old,x)
        assert len(wrong)==1
        if source==POSITIVE:
            assert not omitted_rows(old,lift_sat(kernel,source,dict.fromkeys(range(1,10),1)))
        primitive=len(old)//10
        r=wrong[0]
        assert r<primitive
        free=tuple(map(abs,old[r][:2]))
        local_losses=[]
        for a,b in product(range(2),repeat=2):
            variant=dict(x)
            variant[free[0]]=a
            variant[free[1]]=b
            local_losses.append(len(omitted_rows(old,variant)))
        assert min(local_losses)==1
        def hostile(rng,t):
            mask=t%8
            return tuple(r if mask&(1<<j) else (r+1+j) % primitive for j in range(3))
        results.append((len(old),wrong,local_losses,noisy_right_word(old,x,hostile,aligned_reply)))
    # The exact uncentered signed words can differ. Collision rates depend only on the common port counts.
    r=F(1,results[0][0])
    delta=shared_test_on_disjoint_failures(r,3,5)
    assert delta==F(32,25)*r**2-F(176,375)*r**3 and F(23,10**11)<delta<F(24,10**11)
    return results,delta


if __name__=="__main__":
    print("Rank-two local embeddings, histogram products and literal site choices",plane_prices())
    print("Shared-name recurrences and every complete question on the five-row control",distribution())
    print("Equal public response law on opposite connected gap promises and hostile native scores",opposite_sources())
