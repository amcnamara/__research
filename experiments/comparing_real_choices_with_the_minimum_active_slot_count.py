"""Exhaustive small words, and the scope of a common spare pool."""
from collections import Counter
from functools import reduce
from itertools import product
from operator import xor
from random import Random

from reading_two_capacity_tests_on_the_same_hidden_slots import select
from separating_the_marked_vertices_inside_a_dense_matching_test import shear
from two_families_of_odd_demands_on_the_same_slots import offered


def exhaustive():
    rng=Random(323)
    counts=Counter()
    for trial in range(144):
        a,b,m,s=(rng.randrange(2,6),rng.randrange(2,6),rng.randrange(1,5),
                 rng.choice([1,3,4]))
        sp=[1<<(a+b+i) for i in range(s)]
        M=[]
        for i in range(m):
            X=rng.sample(range(a),rng.randrange(2,a+1))
            Y=rng.sample(range(a,a+b),rng.randrange(2,b+1))
            M.append(sp+[(1<<x)|(1<<y) for x,y in product(X,Y)])
        truth={reduce(xor,row,0) for row in product(*M)}
        P,shift,_=shear(M,trial+43)
        V=[set(T) for T in P]
        # Use only labels that are actually represented in the shear.
        U=reduce(int.__or__,(x for T in M for x in T))
        for y in sorted(set(rng.sample(sorted(truth),min(len(truth),4)))|
                        {rng.randrange(1<<U.bit_length())&U for _ in range(12)}):
            actual=shift(y)
            st,w,log=select(V,actual,flip=True)
            assert st!="outside" and (st=="verified")== (y in truth)
            if w is not None:
                assert reduce(xor,(T[x] for T,x in zip(P,w)),0)==y
            counts[st]+=1
            if log[0][0]=="budget":
                if log[-1][0]=="minimum":
                    counts["weighted"]+=1
                    if st=="verified" and log[0][2]>log[-1][1]:
                        counts["slack"]+=1
                elif log[-1][0] in ("flow","capacity"):
                    counts[log[-1][0]]+=1
                    alt,_,_=select(V,actual,flow=False)
                    assert alt==st
    print("literal",sorted(counts.items()),flush=True)


def multiple():
    """Two elements in each dimension. Check every triple family."""
    A=list(product(range(2),repeat=3))
    yes=total=0
    for subset in range(256):
        T=[a for i,a in enumerate(A) if subset>>i&1]
        if {z for x,y,z in T}!={0,1}:
            continue
        M=[]
        # Pad by duplicating triples. Exactly three spare bits per third label.
        for z in (0,1):
            Q=[(x,y) for x,y,w in T if w==z]
            Q+=Q[:1]*(4-len(Q))
            for x,y in Q:
                M.append([1<<(6+3*z+k) for k in range(3)]+[
                    (1<<i)|(1<<(3+j)) for i,j in product((x,2),(y,2))])
        need=3|(3<<3)|(((1<<6)-1)<<6)
        seen={0}
        for U in M:
            seen={v^w for v in seen for w in U}
        actual=any(x!=u and y!=v and z!=w for x,y,z in T for u,v,w in T)
        assert (need in seen)==actual
        assert select(M,need)[0]=="outside"
        total+=1
        yes+=actual
    print("different spare pools",total,yes)


def growing():
    for t in (3,4,5,7,12,27,60):
        for extra in (False,True):
            M,y,d=offered(t,extra)
            P,shift,_=shear(M,37)
            V=[set(U) for U in P]
            profiles=[]
            for pin in (0,1):
                goal=shift(y^(d*pin))
                st,w,log=select(V,goal,flow=False)
                assert st==("verified" if pin else "empty")
                assert log[-1]==("minimum",2*t+1-2*pin)
                direct,_,cut=select(V,goal,flip=True)
                assert direct==st
                if extra:
                    assert cut[1]==("counts",2*t-1,2*t-1)
                    assert cut[2][:2]==("flow",0)
                    if not pin:
                        _,A,B,I=cut[-1]
                        assert len(A)+len(B)+3==len(M)+len(I)+1
                profiles.append((log[1][1:],log[-1][1],cut[2][:2]))
            print("scaled",t,extra,len(M),profiles,flush=True)


if __name__=="__main__":
    exhaustive()
    multiple()
    growing()
