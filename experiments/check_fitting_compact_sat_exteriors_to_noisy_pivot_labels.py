"""Exhaust empirical fits, sampling moments and native completions after pivot noise."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from fitting_compact_sat_exteriors_to_noisy_pivot_labels import (
    complete_from_pivot_labels, component_fit, fit_certified_active_rows,
)
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def budgets():
    eta = F(1,2**25)
    critical = F(3883,10000)
    honest_even = 16*eta
    entropy = 1200*eta*F(694,1000)
    cases = [(F(0),F(1,100)), (F(1,4),F(4,7)), (F(2,5),F(4,5)),
             (F(49,100),F(49,50)), (F(247,500),F(83,84))]
    evidence = []
    for lam,r in cases:
        h = 1-(1-lam)*r-lam/r
        delta = h*critical-(1/r-1)*honest_even
        evidence.append(delta)
    a,b,c,d,e = evidence
    assert 4*(1-a)**3<1 and 2*(1-b)**13<1 and 2*(1-c)**90<1
    assert d/3-entropy>F(1,10**6) and e-entropy>F(3,10**6)
    assert 1-2*critical>F(144340,646323)+54*eta/F(3231615,16777216)
    return [float(v) for v in evidence]


def exact_moments():
    checked = 0
    for t,lam in product((F(4,5), F(9,10)),(F(1,8),F(1,4))):
        r=t**3
        h,j=1-(1-lam)*r-lam/r,1/r-1
        for numerators in product((-3,-1,0,2,3),repeat=4):
            moments=[]
            for i,n in enumerate(numerators):
                rate=lam if i%2 else lam/3
                m=(1-rate)*t**n+rate*t**(-n)
                z=F(n,3)
                assert m<=1-h*max(0,z)+j*max(0,-z)
                moments.append(m)
            average=sum(moments)/4
            for size in range(1,5):
                without=sum(prod(sample) for sample in combinations(moments,size))/comb(4,size)
                assert without<=average**size
                checked+=1
    return checked


def empirical_minima(rng):
    edges = [(0,1),(1,2),(2,0),(0,1),(2,1)]
    rows=[]
    for i,(u,v) in enumerate(edges):
        w,z=edges[(i+2)%5]
        for p,a,b in ((i+7,u+1,v+1),(-i-7,w+4,z+4)):
            rows.append((p,a*rng.choice((-1,1)),b*rng.choice((-1,1))))
    model=ExteriorComponents(rows,half=1)
    assert len(model.sites)==2
    minima=0
    for observations in product((None,0,1),repeat=5):
        labels={7+i:b for i,b in enumerate(observations) if b is not None}
        best=len(rows)+1
        has_active_word=False
        for bits in product(range(2),repeat=6):
            x=dict(enumerate(bits,1))
            wrong=sum((labels[abs(p)]^(p<0)^x[abs(a)]^(a<0)^x[abs(b)]^(b<0))!=1
                      for p,a,b in rows if abs(p) in labels)
            has_active_word |= all((x[abs(a)]^(a<0))!=(x[abs(b)]^(b<0)) for p,a,b in rows
                                   if abs(p) in labels and labels[abs(p)]==(p<0))
            best=min(best,wrong)
            minima+=1
        result=component_fit(model,labels)
        assert (fit_certified_active_rows(model,labels) is not None)==has_active_word
        assert result.training_errors==best and result.cut_rank==4
        assert literal_score(rows,result.word)==result.native_loss
    return minima


def noisy_fixture(rng):
    """Four balanced frame types per corruption group keep the frozen optimum exact."""
    pcount=96
    # Forty-four inaccurate labels. Each of the four frame types occurs eleven times.
    records=[(wrong,q,u) for wrong,repetitions in ((1,11),(0,13))
             for q,u in product(range(2),repeat=2) for _ in range(repetitions)]
    rng.shuffle(records)
    rows=[]
    observed,perfect={},{}
    raw={pcount+1+i:rng.randrange(2) for i in range(60)}
    defects=0
    for p,(wrong,q,u) in enumerate(records,1):
        h=rng.randrange(2)
        perfect[p]=h
        observed[p]=h^wrong
        for slot in range(30):
            active_truth=(slot>=15)^q
            left=pcount+1+2*slot
            right=left+1
            first=u^(slot%2)
            second=first^int(not active_truth)
            if p<=5 and slot==(20 if not q else 5):
                assert active_truth
                second^=1
                defects+=1
            rows.append(((-1)**(h^active_truth)*p, (-1)**(first^raw[left])*left,
                         (-1)**(second^raw[right])*right))
    assert defects==5 and literal_score(rows,perfect|raw)==0
    # Reference only four nonzero-syndrome entries to certify outright inconsistency.
    for slot in range(30):
        offsets=[((p<0)^(a<0)^(b<0)^1) for p,a,b in rows[slot::30]]
        if slot==0:
            base=offsets
        if slot in (5,20):
            delta={x^y for x,y in zip(base,offsets)}
            if len(delta)>1:
                break
    else:
        raise AssertionError("expected a contradictory parity rectangle")
    model=ExteriorComponents(rows)
    frozen,word=model.complete_pivots(observed,2)
    assert frozen==literal_score(rows,word) and 330-defects<=frozen<=330+defects
    assert 32*frozen>=3*len(rows)
    wrong=[p for p in observed if observed[p]!=perfect[p]]
    good=[p for p in observed if observed[p]==perfect[p]]
    subset=rng.sample(wrong,10)+rng.sample(good,17)
    sparse={p:observed[p] for p in subset}
    learned=component_fit(model,sparse)
    certified=fit_certified_active_rows(model,perfect)
    assert certified is not None and literal_score(rows,certified)==0
    for left in range(pcount+1,pcount+61,2):
        assert learned.word[left]^learned.word[left+1]==raw[left]^raw[left+1]
    assert learned.native_loss==0 and learned.cut_rank==30
    evidence=[]
    for decorated in (False,True):
        _,_,groups=print_native(rows,decorated)
        received,names=transformed([row for group in groups for row in group],rng)
        named={abs(names[p]):value^(names[p]<0) for p,value in sparse.items()}
        result=complete_from_pivot_labels(received,named)
        assert literal_score(received,result.word)==result.native_loss==0
        assert set(result.word)=={abs(v) for row in received for v in row}
        assert result.training_errors==learned.training_errors
        evidence.append((len(received),result.native_loss))
    return frozen,len(rows),len(sparse),learned.training_errors,evidence


if __name__=="__main__":
    print("Five outward sampling margins:",budgets())
    print(f"{exact_moments():,} without-replacement moment and unequal-channel checks")
    print(f"{empirical_minima(Random(911208)):,} direct signed training comparisons")
    print("Frozen/full, sampled labels, training errors and physical words:",noisy_fixture(Random(324995)))
