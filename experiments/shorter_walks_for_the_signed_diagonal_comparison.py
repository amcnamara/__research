"""Check a signed comparison law on two lists of visible walk steps.

All weights use the original list distribution. Conditioning on distinct
entries and making the unused entries equal is part of scoring.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, perm
from random import Random

from parities_for_a_short_change_of_the_public_diagonal import kraw,example,rename,relabel
from using_one_visible_change_to_correct_the_diagonal import correct,guards,incidence


def indicator(A,B,s):
    return A[s:]==B[s:] and len(set(A[:s]))==len(set(B[:s]))==s


def ratio(d,t,s):
    return Q(d**(t+s),perm(d,s)**2)


def histogram(d,t):
    count=[Counter() for _ in range(t+1)]
    cap=Q((3*t)**2,d*d)
    weights=[cap**(t-s)*ratio(d,t,s) for s in range(t+1)]
    denom=d**(2*t)*sum(cap**i for i in range(t+1))
    mixture=Counter()
    for pair in product(range(d),repeat=2*t):
        A,B=pair[:t],pair[t:]
        v=0
        for i in pair:
            v^=1<<i
        weight=0
        for s in range(t+1):
            if indicator(A,B,s):
                count[s][v]+=1
                weight+=weights[s]
        mixture[v]+=weight
    assert sum(mixture.values())==denom
    p=sum(cap**(t-s)/comb(d,s) for s in range(t+1))
    assert d**(2*t)*p==mixture[0]
    for s in range(t+1):
        assert sum(count[s].values())*ratio(d,t,s)==d**(2*t)
        for z in range(1<<d):
            b=z.bit_count()
            if b&1 or b>2*s or s+b//2>d:
                assert not count[s][z]
            else:
                # Choose half the private positions from z for the first list.
                # Then the common positions outside z and both orders.
                expected=comb(b,b//2)*comb(d-b,s-b//2)*perm(s,s)**2*d**(t-s)
                assert count[s][z]==expected
    print('reweighted',d,t,d**(2*t),len(mixture),mixture[0]/denom,flush=True)


def hazards(d,t,r,Qmax):
    assert 1<=Qmax and 0<=r<=Qmax
    u=Q(Qmax*t,d)
    assert u<=Q(1,2)
    rho=64*u*u
    n=d-r
    assert n>=t
    probs=[[Q(comb(r,i)*comb(n,s-i),comb(d,s)) for i in range(min(s,r)+1)]
           for s in range(t+1)]
    for s in range(t+1):
        p=probs[s]
        assert sum(p)==1 and p[0]>=1-u and all(v<=u**i for i,v in enumerate(p))
    mask_min=None
    neg=0
    for j in range(n+1):
        X=[abs(Q(kraw(n,j,s),comb(n,s))) for s in range(t+1)]
        F=B=0
        for s,p in enumerate(probs):
            D=p[0]*X[s]
            H=sum((p[i]*X[s-i] for i in range(1,len(p))),Q(0))
            assert 0<=H<=B
            local=D*D-2*D*H-H*H
            F=rho*F+local
            assert F>=(X[s]+B)**2/16
            B=u*(X[s]+B)
        mask_min=F if mask_min is None else min(mask_min,F)
        neg+=int(local<0)
    assert mask_min>=0
    cost=sum(rho**(t-s)/comb(d,s) for s in range(t+1))
    base=sum(rho**(t-s) for s in range(t+1))
    q=Q(3*d,t)*rho
    if q<1:
        assert cost*comb(d,t)/base<=1/(1-q)
    return neg,float(mask_min),float(cost*comb(d,t)/base)


def physical(seed=551):
    rng=Random(seed)
    F=example('clique',13,rng)
    n,H=F.full()
    perm,H=rename(n,H,rng)
    loops=incidence(n,H)
    delta=guards(loops,H)
    bank=[correct(loops,delta,i) for i in range(6)]
    steps=Counter()
    signs=[]
    for j in range(16):
        x,y=[relabel(z,perm) for z in F.pair(j)]
        A,B=F.direct(F.raw(j),positions=True)
        steps[A,B]+=1
        signs.append(([1-2*(c(x)^c(y)) for c in bank],A==B))
    assert len(steps)==16 and set(steps.values())=={1}
    for i in range(6):
        raw=sum(s[i] for s,_ in signs)
        assert Q(raw,16)==-Q(1,4)
        for rho in (Q(0),Q(1,8),Q(1,4),Q(1,2)):
            # At s=0 the event is that both indices coincide.
            weighted=sum(x[i]*(1+4*rho*b) for x,b in signs)/(16*(1+rho))
            assert weighted==(rho-Q(1,4))/(1+rho)
            assert (weighted>=0)==(rho>=Q(1,4))
    print('critical neutral weight',n,len(H),len(steps),Q(1,4))


def run():
    for d,t in ((4,1),(4,2),(4,3),(6,2),(8,2),(8,3)):
        histogram(d,t)
    physical()
    for d,t,Qmax in ((64,2,1),(128,4,2),(256,8,4),(256,2,1),
                     (1024,5,1),(4096,5,1),(4096,4,4)):
        for r in sorted(set((1,Qmax))):
            print('challenges',d,t,r,Qmax,*hazards(d,t,r,Qmax),flush=True)


if __name__=='__main__':
    run()
