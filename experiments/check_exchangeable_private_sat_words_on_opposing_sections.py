"""Replay explicit multiset assignments and both native words at the exchangeability ceiling."""

from collections import Counter
from fractions import Fraction
from itertools import combinations,permutations
from math import comb
from random import Random
from unittest.mock import patch

from check_coupled_parity_fiber_words_on_signed_sat_stars import cost
from check_optimal_words_on_opposing_shared_sat_bank_sections import EXPECTED
from check_shared_first_sites_on_numbered_parallel_sat_cells import conserved,raw_input
from check_signed_sections_on_identical_shared_bank_sat_addresses import signed_pair,changed_incoming
from exchangeable_private_counts_on_opposed_sat_banks import (
    ExchangeablePrivateWords,placement_rewards,private_packing,verify_private,
)
from finite_packing_of_shared_bank_sat_words import budget
from packing_distinct_signed_bank_marginals_on_sat_cells import MixedSignedBankWords


def permutations_and_duals():
    totals=0
    for a in (2,7,12):
        _,rewards=placement_rewards(3,1,a,15-a,a%2)
        for t,k in rewards.items():
            hits=sum(min(a,i)+min(a,j)+min(15-a,l)<=budget(3) for i,j,l in permutations(t))
            assert hits==2*k
            totals+=6
        symbolic=private_packing(3,1,a,15-a,a%2,True)
        assert symbolic[0]==private_packing(3,1,a,15-a,a%2)[0]
    counts=tuple(comb(15,j) if j%2==0 else 0 for j in range(16))
    choices,rewards=placement_rewards(3,1,12,3,0)
    _,prices,law=private_packing(3,1,12,3,0)
    for bad_prices,bad_law,error in (((0,)*16,law,"underpriced"),(prices,{(0,0,0):2**20},"capacity")):
        try:
            verify_private(3,counts,choices,rewards,bad_prices,bad_law)
        except ValueError as exc:
            assert error in str(exc)
        else:
            raise AssertionError("a corrupted private-count certificate passed")
    print("direct conditional permutation sums and three exact solver controls",totals,flush=True)


def physical(n,r,decorated):
    aligned,raw=signed_pair(n,r,decorated)
    _,x=raw_input(aligned,0,n)
    read=MixedSignedBankWords(raw.printed,range(11*n),x)
    symmetric=ExchangeablePrivateWords(read)
    edited=MixedSignedBankWords(raw.printed,range(11*n),changed_incoming(x,n,r))
    with (patch("packing_distinct_signed_bank_marginals_on_sat_cells.typed_packing",side_effect=AssertionError),
          patch("exchangeable_private_counts_on_opposed_sat_banks.private_packing",side_effect=AssertionError)):
        v=symmetric.probability()
        for mode,observed in enumerate((read,edited)):
            assert observed.best_probability()==EXPECTED[n,mode]
            score,word=observed.draw(Random(8421))
            conserved(observed,word)
            assert score==cost(raw,word)
    expected={3:Fraction(1719400711,3221225472),6:Fraction(13617189657,21474836480)}
    assert v==expected[n]<Fraction(2,3)
    try:
        ExchangeablePrivateWords(edited)
    except ValueError as exc:
        assert "parities differ" in str(exc)
    else:
        raise AssertionError("an exchangeable vector cannot have unlike marginal parities")

    best=None
    instances=0
    for key,m in read.common_counts.items():
        a,b=key
        _,_,law=symmetric.conditional(key)
        count,rewards=placement_rewards(n,r,a,b,a%2)
        for t,w in law.items():
            assert w>0
            k=rewards[t]
            if 0<k<count:
                candidate=(min(k,count-k),a,t)
                if best is None or candidate>best:
                    best=candidate
        instances+=len(rewards)
    on_optimum=best is not None
    if best is None:
        for a in range(16):
            count,rewards=placement_rewards(n,r,a,15-a,a%2)
            for t,k in rewards.items():
                if 0<k<count:
                    candidate=(min(k,count-k),a,t)
                    if best is None or candidate>best:
                        best=candidate
    assert best is not None
    _,a,t=best
    shared=(1<<a)-1
    rng=Random(51041)
    traces=[]
    for positions in combinations(range(n),r):
        assigned=[0]*n
        for members,items in ((read.members[1],[t[i] for i in positions]),
                              (read.members[0],[x for i,x in enumerate(t) if i not in positions])):
            for cell,count in zip(members,items,strict=True):
                assigned[cell]=count
        score,word=symmetric.lift(shared,assigned,rng)
        conserved(read,word)
        assert cost(raw,word)==score
        traces.append(score)
    count,rewards=placement_rewards(n,r,a,15-a,a%2)
    assert len(traces)==count and sum(16*s < 495*n for s in traces)==rewards[t]
    draws=[]
    for _ in range(6):
        score,word=symmetric.draw(rng)
        conserved(read,word)
        assert cost(raw,word)==score
        draws.append(score)
    print("exchangeable optimum, tested multiset counts, chosen positive atom and physical assignment losses",
          n,decorated,v,instances,on_optimum,a,t,Counter(traces),draws,flush=True)
    return v,instances,on_optimum,a,t,traces,draws


if __name__=="__main__":
    permutations_and_duals()
    for n,r in ((3,1),(6,3)):
        assert physical(n,r,False)==physical(n,r,True)
