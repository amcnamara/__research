"""Unbounded affine codimension over coupled polar pairs."""
from random import Random

from interleaving_polar_components_with_crossing_affine_equations import (
    given,merge,pair)
from recovering_independent_polar_components_from_mixed_rows import (
    acquire,data,fill,read,solve,solver)
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from check_all_affine_moves_against_the_public_directions import answers
from check_public_translations_after_resolving_flag_values import encode
from itertools import permutations


def enlarged(t,k):
    if not 1<=k<=t:
        raise ValueError
    F=[p for i in range(t) for p in pair(i)]
    F.extend({2<<(6*i)} for i in range(2*t))
    F.extend({0}|{x<<(12*i) for i in range(j,t,k) for x in (16,32,1024,2048)}
             for j in range(k))
    return 12*t,F


def tally(n,F):
    _,_,C=data(n,F)
    return len(C)-len(solver(C)[1])


def placements():
    # Omit the charge to distinguish placements that spend nothing.
    _,F=enlarged(1,1)
    F=F[:-1]
    X=answers(12,F)
    assert len(X)==25
    assert len(answers(*enlarged(1,1)))==12
    print("mass",len(X),len(answers(*enlarged(1,1))))
    A,B=given(1)
    cost={}
    for p in permutations(A):
        for q in permutations(B):
            w=merge(12,F,[p,q],None)
            if w is None:
                continue
            cost[len(w.tests)]=cost.get(len(w.tests),0)+1
            assert len(fill(12,F,p+q).tests)>=1
            assert len(fill(12,F,q+p).tests)>=1
    assert cost=={0:80,1:183,2:57,3:4}
    print("supplied",cost,flush=True)


def residual(t,k):
    n,F=enlarged(t,k)
    assert tally(n,F)==n+k
    R=mixed(n,F,37)
    old=solve(n,R,join=False,max_jumps=4,draw=Random(7).getrandbits)
    st,x,log=solve(n,R,max_jumps=4,draw=Random(7).getrandbits)
    assert old[2][-1][1]>=t and st=="verified" and log[-1]==("tests",k)
    print("mixed",n,n+k,old[2][-1][1],k,x,flush=True)


def printed(t,k,sign):
    n,F=enlarged(t,k)
    rows,_=encode(n,mixed(n,F,37),sign,14)
    d,R,expand,_,free=acquire(rows)
    assert d==n and not free and tally(d,R)==n+k
    st,w,log=read(rows,max_jumps=4,draw=Random(7).getrandbits)
    assert st=="verified" and log[-1]==("tests",k)
    x=solve(n,R,max_jumps=4,draw=Random(7).getrandbits)[1]
    assert expand(x)==w
    print("signed",n,sign,len(rows),k,x,flush=True)


if __name__=="__main__":
    placements()
    for t,k in [(1,1),(2,1),(2,2),(3,2)]:
        residual(t,k)
    for sign in (0,1):
        printed(2,2,sign)
