"""Check the polar families, failed local choices and paid jumps by enumeration."""
from collections import Counter
from functools import cache
from random import Random

from acquiring_an_order_before_mixed_affine_readouts import (
    add,basis,differ,families,labels,multiply,order,polar,solve,
    terms,thin,units,unpack)
from choosing_two_affine_factors_by_their_common_difference import column,factors
from inserting_unary_guards_between_ordered_polar_planes import fill
from check_all_affine_moves_against_the_public_directions import answers
from repairing_private_pairs_on_a_common_quadratic_space import mixed


def instance(n,seed):
    rng=Random(seed)
    U=units(n)
    def form(V):
        return {y for y in V+[0] if rng.randrange(2)}
    H=[multiply({y},form(U[j+1:])) for j,y in enumerate(U)]
    return H+[form(U) for _ in range(1+seed%3)]


def roots(n,F):
    pos={t:i for i,t in enumerate(terms(n,2))}
    enc=lambda f:sum(1<<pos[t] for t in polar(f))
    result={}
    H=thin(n,F)
    for z in range(1,1<<len(H)):
        f=add(H,z)
        if enc(f) and factors(n,f):
            result[enc(f)]=f
    return result,enc


def paths(n,F):
    rows,enc=roots(n,F)
    R=list(rows)
    move={v:sum(int(bool(differ(f,v)))<<j for j,f in enumerate(rows.values()))
          for v in range(1,1<<n)}
    @cache
    def height(X):
        if not X:
            return 0
        return 1+max(height(X&~m) for m in set(move.values()) if X&m)
    allz=(1<<len(R))-1
    assert height(allz)==len(basis(R))
    return R,move,height,allz


def bad():
    F=instance(6,4081)
    R,move,height,allz=paths(6,F)
    assert set(answers(6,F))=={0}
    v=6
    T=[a for i,a in enumerate(R) if not move[v]>>i&1]
    assert len(basis(c>>1 for c in column(F,v)))==1
    assert (len(basis(R)),len(basis(T)),height(allz^move[v]))==(5,4,3)
    print("ordered height loss",v,len(R),len(T),5,4,3)
    H=instance(4,288)
    R,move,height,allz=paths(4,H)
    assert sorted(answers(4,H))==[0,2,9,12]
    eligible={m for v,m in move.items() if len(basis(c>>1 for c in column(H,v)))==1}
    assert eligible=={9,6}
    for mask in eligible:
        a,b=[a for j,a in enumerate(R) if mask>>j&1]
        assert a^b not in R
    print("all moving pairs lack a lift",sorted(eligible))
    for n,G in ((4,H),(6,F)):
        for chart in (G,mixed(n,G,37)):
            P=order(n,chart,1)
            assert len(P)==n-1 and fill(n,chart,P) is not None
            assert order(n,chart,0) is None


def check_families(n,F):
    S=thin(n,[polar(f) for f in F])
    actual,enc=roots(n,F)
    represented=set()
    for _,g,W in families(n,F,labels(n,S)):
        for z in range(1<<len(W)):
            b=0
            for j,h in enumerate(W):
                if z>>j&1:
                    b ^= h
            c=enc(multiply(g,unpack(b)))
            if c:
                represented.add(c)
    assert represented==set(actual)


def run():
    tally=Counter()
    for n in range(3,10):
        for j in range(64):
            H=mixed(n,instance(n,j),23)
            X=answers(n,H)
            check_families(n,H)
            status,x,log=solve(n,H,max_jumps=3,scale=2,draw=Random(j+5).getrandbits)
            assert status!="outside" and (x is None or x in X)
            assert (status=="verified")==bool(x is not None)
            tally[status,bool(X)]+=1
    print("direct census",sum(tally.values()),dict(sorted(tally.items())))


if __name__=="__main__":
    bad()
    run()
