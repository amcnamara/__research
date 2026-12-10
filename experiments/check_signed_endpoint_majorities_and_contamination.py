"""Exact mixed Bernoulli tails, extremal conditional fields and per-query perturbations."""
from fractions import Fraction
from itertools import product
from math import comb
from random import Random
from types import SimpleNamespace

import networkx as nx

from degree_one_calibrators_for_a_signed_prism_vacancy_census import (
    identical_vote_coin, independent_majority, partition_from_endpoints, reconstructed_vacancy, threshold,
)


def vote_patterns(positive,negative,fair,p):
    m=positive+negative+fair
    a,d=p.numerator,p.denominator
    numerator=0
    for i,j,t in product(range(positive+1),range(negative+1),range(fair+1)):
        if 2*(i+j+t)>m:
            numerator+=comb(positive,i)*comb(negative,j)*comb(fair,t)*a**(i+negative-j)*(d-a)**(positive-i+j)
    return Fraction(numerator,d**(positive+negative)*2**fair)


def homogeneous():
    tests=0
    pmax=Fraction(64,65)
    rates=[Fraction(1,2)+(pmax-Fraction(1,2))*j/16 for j in range(17)]
    for m in range(1,16,2):
        for a in range(m+1):
            for b in range(m-a+1):
                f=m-a-b
                seq=[vote_patterns(a,b,f,p) for p in rates]
                assert seq==sorted(seq,reverse=a<b)
                coin=identical_vote_coin(a,b,f)
                assert coin==(seq[0]+seq[-1])/2
                radius=abs(seq[-1]-seq[0])/2
                assert radius<=Fraction(1,4)-Fraction(1,2*65**m)
                assert max(abs(z-coin) for z in seq)==radius
                assert Fraction(1,2**(13*m+217))<Fraction(1,2*65**m)
                tests+=len(seq)
    print("signed majority ground envelopes and exact midpoint checks",tests,flush=True)


def edge_rates(k,p):
    """Integer convolution followed by exact division when a reference endpoint changes sign."""
    m=3*k+1
    a,d=p.numerator,p.denominator
    weights=[comb(k,i)*a**i*(d-a)**(k-i) for i in range(k+1)]
    for _ in range(m):
        weights=[2*x+y for x,y in zip(weights+[0],[0]+weights,strict=True)]
    denom=d**k*3**m
    ans=[]
    for j in range(m+1):
        ans.append(Fraction(sum(weights[2*k+1:]),denom))
        if j==m:
            break
        quotient=[0]*(len(weights)-1)
        tail=0
        for h in range(len(weights)-1,0,-1):
            tail=weights[h]-2*tail
            quotient[h-1]=tail
        assert weights[0]==2*quotient[0] and all(x>=0 for x in quotient)
        weights=[x+2*y for x,y in zip(quotient+[0],[0]+quotient,strict=True)]
    return ans


def adversaries():
    p0,p1=Fraction(33,65),Fraction(64,65)
    critical=Fraction(1789,3968)
    for bias in (Fraction(0),Fraction(1,3),critical,Fraction(1,2),Fraction(2,3),Fraction(1)):
        small=independent_majority((p0,p0,bias))
        large=independent_majority((p1,p1,bias))
        assert large-small==Fraction(3007,4225)-Fraction(1984,4225)*bias
        assert (large-small>Fraction(1,2))==(bias<critical)
    assert (independent_majority((p1,p1,Fraction(1,3)))-independent_majority((p0,p0,Fraction(1,3))))/2-Fraction(1,4)==Fraction(1399,50700)
    # Common contamination can keep both one-site marginals fixed and change their joint law.
    for p,t in product((p0,p1), (Fraction(1,1000),Fraction(1,130))):
        ideal=[(1-p)**2,(1-p)*p,p*(1-p),p*p]
        diagonal=[1-p,0,0,p]
        adv=[(1-t)*a+t*b for a,b in zip(ideal,diagonal,strict=True)]
        assert adv[3]!=p*p and adv[3]+adv[1]==adv[3]+adv[2]==p
        assert sum(abs(a-b) for a,b in zip(ideal,adv,strict=True))/2<=t
    error=Fraction(1,4)+Fraction(1,130)+Fraction(1,16)
    candidates,nonmonotone,worst=0,0,Fraction(0)
    for k in (1,4,16,64):
        for p in (Fraction(1,2),p0,Fraction(3,5),Fraction(2,3),Fraction(3,4),Fraction(9,10),p1):
            true=edge_rates(k,p)
            if k<=4:
                for j,y in enumerate(true):
                    assert y==independent_majority([p]*k+[Fraction(2,3)]*j+[Fraction(1,3)]*(3*k+1-j))
            low=[max(0,z-error) for z in true]
            high=[min(1,z+error) for z in true]
            outcomes=set()
            for j,z in enumerate(high):
                if z>=Fraction(1,2) and all(x<Fraction(1,2) for x in low[:j]):
                    v=low.copy()
                    v[j]=z
                    outcomes.add(reconstructed_vacancy(k,v))
                    nonmonotone+=int(any(a>b for a,b in zip(v,v[1:])))
                    candidates+=1
            if all(x<Fraction(1,2) for x in low):
                outcomes.add(reconstructed_vacancy(k,low))
            assert {reconstructed_vacancy(k,v) for v in (low,high)}<=(outcomes or {None})
            if k==64:
                worst=max(worst,max(abs(v-p) for v in outcomes))
    # Fixed, reused randomness passes the single-request marginal but cannot amplify.
    rate=Fraction(12416,12675)-Fraction(1,4)
    for repeats in (1,3,31,255):
        assert sum(2*(repeats if u<rate.numerator else 0)>repeats
                   for u in range(rate.denominator))==rate.numerator
    print("critical calibration, residual per-sign margin, possible first crossings, nonmonotone tapes,"
          " maximum error among radius-5/16+1/130 responses at k=64",critical,Fraction(1399,50700),candidates,nonmonotone,worst,flush=True)


def deletion():
    n=5
    graph=nx.cycle_graph(n)
    calls=[]
    rng=Random(53002)
    k,samples=8,193
    def prepare(sub,v,copies):
        order=list(sub)
        edges=[(order.index(x),order.index(y)) for x,y in sub.edges]
        independent=[mask for mask in range(1<<len(order)) if all(not(mask>>x&mask>>y&1) for x,y in edges)]
        p=Fraction(sum(not((s>>order.index(v))&1) for s in independent),len(independent))
        rates=edge_rates(copies,p)
        calls.append((tuple(order),v,p,len(rates)))
        return SimpleNamespace(printed=rates,pins=None,observations=None,targets=tuple(range(copies)),
                               endpoints=tuple(range(3*copies+1)),taps=lambda j:j)
    counter=0
    def coin(rates,_pins,_observations,j):
        nonlocal counter
        counter+=1
        p=max(0,min(1,rates[j]+(Fraction(1,8) if j%2 else -Fraction(1,8))))
        p=Fraction(p)
        return int(rng.randrange(p.denominator)<p.numerator)
    estimate=partition_from_endpoints(graph,k,samples,prepare,coin)
    truth=Fraction(1)
    for _,_,p,_ in calls:
        truth/=p
    assert truth==11 and len(calls)==n and counter==n*(3*k+2)*samples and 8<estimate<16
    print("original deletions, arguments, fresh scalar samples, estimated vs exact partition",
          n,n*(3*k+2),counter,estimate,truth,flush=True)


if __name__=="__main__":
    homogeneous()
    adversaries()
    deletion()
