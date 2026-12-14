"""Price every old single cut and compare small truth sets after both cuts."""
from itertools import combinations
from random import Random

from acquiring_an_order_before_mixed_affine_readouts import units
from removing_a_global_quadratic_before_local_guard_recovery import (
    candidates,recover as single)
from trying_both_quadratic_connections_before_the_guard_chart import (
    cuts,divide,excess,mixed,multiply,one,ordered,plane,polar,recover,split,
    suffix_tree,thin,tree_filters,values)


def gap(t):
    n=6*t
    F=[f for j in range(t) for f in one(j)]
    for j,f in enumerate((8,32)):
        q=multiply({0,2} if j else {2},{0}|{f<<(6*i) for i in range(1,t)})
        F[j]^=q
        F.append(q)
    assert values(F,0)
    P=thin(n,[polar(f) for f in F])
    costs={}
    for mask,kind,_ in candidates(n,P,[]):
        K=divide(P,mask)[0] if mask else P
        costs.setdefault(kind,[]).append(max(excess(n,K,split(n,K))))
    assert costs["span"]==[2*t-2]
    assert len(costs["omit"])==4*t+2 and min(costs["omit"])==2*t-3
    assert costs["star"]==[2*t-1]*2 and single(n,F,bound=2) is None
    log=[]
    R,C,Q,W=recover(n,F,bound=2,log=log)
    assert len(C)==t and len(Q)==2 and not W.tests
    target=tuple((1<<(4*t+j))|(1<<j) for j in (0,1))
    assert log[0][3]==target
    assert any(m==target for m,_ in cuts(n,list(map(plane,P)),(2,),(),6))
    status,y=tree_filters(n,R,W,Q,suffix_tree(n))
    x=ordered(n,W,Q,Random(7).getrandbits)
    assert status=="verified" and x is not None
    assert not values(F,x) and not values(F,y)
    print("growing",n,{k:(min(v),max(v),len(v)) for k,v in costs.items()},
          log[0],x,y,flush=True)


def small():
    n=6
    rng=Random(15155024)
    U=units(n)
    cube=range(1<<n)
    def pick(seq):
        return {u for u in seq if rng.randrange(2)}
    def extra(j):
        if j%2:
            return multiply(pick(U+[0]),pick(U+[0]))^pick(U+[0])
        return pick([a|b for a,b in combinations(U,2)])^pick(U+[0])
    counts=[0]*4
    for i in range(120):
        F=[multiply({a}|pick([0]),{b}|pick([0])) for a,b in zip(U[::2],U[1::2])]
        F+=[pick(U+[0]) for _ in range(i%3)]
        F+=[extra(i%2),extra(i//2%2)]
        if not i%13:
            F+=[F[0]^F[-1]^{0}]
        G=mixed(n,F,i+39)
        words=[x for x in cube if not values(G,x)]
        log=[]
        result=recover(n,G,bound=1,log=log)
        if result is None:
            assert not words and log==[("contradiction",)]
            counts[0]+=1
            continue
        R,_,Q,W=result
        assert [x for x in cube if not values(R+Q,x)]==words
        x=ordered(n,W,Q,rng.getrandbits)
        counts[1+bool(words)]+=1
        if x is not None:
            assert x in words
            counts[3]+=1
    print("constant, empty, feasible, found",counts,flush=True)


if __name__=="__main__":
    for t in (6,8,12):
        gap(t)
    small()
