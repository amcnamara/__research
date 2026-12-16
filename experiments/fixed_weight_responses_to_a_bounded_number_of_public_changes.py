"""Finite spectrum for exactly r changed positions.

The parameter q counts touched vertices. The emitted correction, more
restrictively, uses at most 2q-2 individual signed positions for q>=1.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb,factorial

from adding_a_local_correction_to_a_public_parity import Cut
from choosing_two_public_cells_after_shared_products_cancel import (
    incidence,guards,screen,
)
from double_hits_against_the_best_parity_at_exact_distance import spectrum
from square_root_gain_from_the_dummy_public_differences import shape,arity


@lru_cache(None)
def optimum(N,r,q):
    """Return the best sign bias, outside weight and response by hit count."""
    assert 0<=q<=N and 1<=r<=N
    columns=[spectrum(N-q,r-j) for j in range(q+1)]
    weights=[comb(q,j) for j in range(q+1)]
    def loss(a):
        return a[0]-sum(z*abs(b) for z,b in zip(weights[1:],a[1:]))
    best,w=min((loss(v),i) for i,v in enumerate(zip(*columns)))
    return Q(-best,comb(N,r)),w,tuple([0]+[int(y[w]>0) for y in columns[1:]])


def emit(local,masked,hit):
    """Write the hit response as a derivative on the displayed cells."""
    q=len(local)
    assert len(hit)==q+1 and hit[0]==0
    linear=sum(1<<(i-1) for i,_ in masked)
    if q and hit[1]:
        linear ^= sum(1<<(i-1) for i,_ in local)
    if q<2:
        return Cut(linear,(),0)
    # Increment the hit count from left to right. The contribution
    # of the jth change is the first difference of the desired bit.
    # Charge the constant part of that difference in the ordinary mask.
    a=tuple(abs(v)-1 for _,v in local[:-1])
    b=tuple(i-1 for i,_ in local[1:])
    adjust=sum((v<0)<<i for i,(_,v) in enumerate(local[:-1]))
    table=0
    for pattern in range(1<<(2*q-2)):
        pos=ans=0
        for j in range(q-1):
            pos+=((pattern^adjust)>>j)&1
            ans^=((pattern>>(q-1+j))&1) & (hit[pos+1]^hit[pos]^hit[1])
        table|=ans<<pattern
    return Cut(linear,a+b,table)


def indices(n,H,N):
    sites=incidence(n,H)
    assert 1<=N<=len(sites)
    all_sites=list(zip(sites,guards(sites,H),strict=True))
    if N==len(sites):
        return all_sites
    keep=set(screen(n,H)[0])
    if len(keep)>N:
        raise ValueError
    return sorted(all_sites,key=lambda entry: entry not in keep)[:N]


def choose(n,H,q,bits,capacity=None):
    """Here q is fixed and capacity is a public family parameter function."""
    try:
        k=next(k for k in range(2,n.bit_length()) if n==arity(*shape(k)))
        N=capacity(k) if capacity else shape(k)[1]
        entries=indices(n,H,N)
        _,w,hit=optimum(N,2*k,q)
        count=factorial(N)
        rank=bits(n+count.bit_length())%count
        order=[]
        while entries:
            rank,j=divmod(rank,len(entries))
            order.append(entries.pop(j))
        return emit(order[:q],order[q:q+w],hit)
    except (AssertionError,ValueError,IndexError,KeyError,StopIteration):
        return Cut(bits(n),(),0)


def outcomes(entries,r,q,X,Y):
    """Enumerate the law for one supplied ordered pair on a small print."""
    N=len(entries)
    bias,w,hit=optimum(N,r,q)
    wins=cases=0
    for chosen in combinations(entries,q):
        rest=[v for v in entries if v not in chosen]
        for mask in combinations(rest,w):
            cut=emit(chosen,mask,hit)
            assert len(cut.nonlinear)<=max(0,2*q-2)
            wins+=cut(X)^cut(Y)
            cases+=1
    assert Q(2*wins-cases,cases)==bias
    return wins,cases
