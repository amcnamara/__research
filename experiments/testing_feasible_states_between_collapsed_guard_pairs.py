"""Exact affine cut states on solutions after all the common guards activate."""
from collections import Counter

from pricing_new_affine_links_after_a_guard_is_pinned import (
    affine,basis,bits,charge,family,merge,pin,units)
from check_a_fixed_prime_host_on_both_public_signs import all_corners
from checking_a_mixed_guard_path_without_translations import odd_center


def edges(B):
    m=len(B)
    assert all(0<=r<1<<m for r in B)
    return [r<<m for r in B]+[0]*m


def experiment(B):
    M=edges(B)
    n=len(M)
    h=2*n
    raw=pin(h+1,family(M),1<<h,1)
    assert len(affine(h,raw))==n
    U=units(n)
    C=[[i,i<<n] for i in U]
    A=[(i<<n)|r for i,r in zip(U,M)]
    F=[{i|(i<<n)} for i in U]+[set(bits(a)) for a in A]
    assert set(affine(h,F))==set(basis(A))
    assert charge(A,C)==(sum(bool(r) for r in M),sum(not r for r in M),0)
    assert merge(h,F,[[p] for p in F[:n]],0).outputs==()

    def debt(w):
        return sum(((a&w).bit_count()&1)<<j for j,a in enumerate(A))

    def legal(w):
        return not (w & (w>>n)) and not debt(w)

    Y=[(a<<len(B))|(debt(a<<len(B))<<n) for a in range(1<<len(B))]
    assert all(legal(w) for w in Y)
    mask=(1<<n)-1
    dist=Counter()
    swaps=0
    for S in range(1<<n):
        T=mask^S
        H=S|(S<<n)
        blocks=[[z for i,Ci in zip(U,C) if W&i for z in Ci] for W in (S,T)]
        rank=charge(A,blocks)[0]
        assert rank==sum(len(basis(r&V for i,r in zip(U,M) if i&W))
                         for W,V in [(S,T),(T,S)])
        seen={debt(w&H):w for w in Y}
        assert len(seen)==1<<rank
        for p,x in seen.items():
            for q,y in seen.items():
                assert legal(y^((x^y)&H))==(p==q)
                swaps+=1
        if n<=3*S.bit_count()<=2*n:
            dist[rank]+=1
    print("half",len(B),"solutions sampled",len(Y),"cuts",mask+1,
          "swaps",swaps,"balanced ranks",sorted(dist.items()),flush=True)
    return min(dist)


if __name__=="__main__":
    for val in range(1<<4):
        experiment([val&3,val>>2])
    assert experiment([51,46,29,39,61,54])>=2
    all_corners()
    odd_center()
