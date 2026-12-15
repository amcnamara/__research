"""Signed compressed prints. No original slot coordinates go to the reader."""
from itertools import combinations
from random import Random
from recovering_guarded_hole_menus_after_all_parities import (
    eliminate,plane,polar,values)
from splitting_the_exterior_kernel_of_paired_slots import substitution
from recovering_paired_slots_of_an_arbitrary_red_matching import paired,rows,encode


def instance(k,missing=False):
    if missing:
        E=[(a,b,int((a,b) in [(0,1),(2,3)]))
           for a,b in combinations(range(4),2) if (a,b)!=(1,3)]
    else:
        E=[(a,b,int(b<3)) for a,b in combinations(range(4),2)]
    M,d=paired(4,E,0,1)
    N,F=rows(M,d(k))
    n,G,section=eliminate(N,F)
    return N,F,n,G,section


def transformed(n,G,seed):
    rng=Random(seed)
    L=[(2<<i)|rng.randrange(2) for i in range(n)]
    for _ in range(n):
        i,j=rng.sample(range(n),2)
        L[i]^=L[j]
    rng.shuffle(L)
    def old(x):
        return sum(((((v>>1)&x).bit_count()^v)&1)<<i for i,v in enumerate(L))
    transform=substitution(n,old)
    H=[transform(f) for f in G]
    for _ in range(len(G)*2):
        i,j=rng.sample(range(len(G)),2)
        H[i]^=H[j]
    for i,f in enumerate(H):
        if len(polar(f))<4 or plane(polar(f)):
            f^=next(g for g in H if g is not f and len(polar(f^g))>=4 and not plane(polar(f^g)))
    return old,H


def printed(k,sign,missing=False):
    N,F,n,G,section=instance(k,missing)
    old,H=transformed(n,G,389)
    C,_,P=encode(n,H,sign,14,preserve=True,with_primary=True)
    def restore(u):
        x=old(u)
        assert not values(H,u) and not values(G,x)
        w=section(x)
        assert not values(F,w)
        return w
    return n,C,P,restore
