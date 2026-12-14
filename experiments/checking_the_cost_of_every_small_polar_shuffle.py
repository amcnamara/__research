"""Direct checks using all local orders and small prefix shuffles."""
from collections import Counter
from itertools import permutations
from random import Random

from interleaving_polar_components_with_crossing_affine_equations import (
    charge,given,merge,one,pair,source)
from inserting_unary_guards_between_ordered_polar_planes import (
    fill,plane,polar,sample)
from choosing_two_affine_factors_by_their_common_difference import add,first
from repairing_private_pairs_on_a_common_quadratic_space import linear_chart,mixed


def count(n,F,P):
    W=fill(n,F,P)
    return None if W is None else len(W.outputs)


def shuffles(C):
    if not any(C):
        yield []
    for i,row in enumerate(C):
        if row:
            for tail in shuffles(C[:i]+[row[1:]]+C[i+1:]):
                yield [row[0]]+tail


def one_pair():
    U,V=given(1)
    R=one(0)
    assert [i for i in range(1,16)
            if len(plane(6,polar(add(R,i))))==2]==[1,2,3,4,8]
    assert fill(6,R,[polar(add(R,3))]+U[1:]) is None
    assert first(12,pair(0)+[charge(1)]) is None
    for i in range(2):
        S=[U,V][i]
        H=Counter(count(12,one(i),list(P)) for P in permutations(S))
        assert H=={0:18,None:6}
    for a,b in ((U,V),(V,U)):
        H=Counter(count(12,pair(0),L+M)
                  for L in permutations(a) for M in permutations(b))
        assert H=={1:324,None:252}
    print("contiguous per orientation",H,flush=True)
    for nlinks in range(4):
        F=(pair(0)+[charge(1)])[:8+nlinks]
        H=Counter(count(12,F,P) for P in shuffles([U,V]))
        assert H==[{0:70},{0:53,1:17},{0:36,1:34},{1:36,2:34}][nlinks]
        for limit in (0,1,None):
            best=merge(12,F,[U,V],limit)
            expected=min(H)
            assert (best is None)==(limit is not None and limit<expected)
            if best:
                assert len(best.outputs)==expected
        print("links",nlinks,H,flush=True)


def growing(t):
    n,F=source(t)
    P=given(t)
    assert first(n,F) is None
    assert merge(n,F,P,0) is None
    assert count(n,F,sum(P,[]))>=t
    W=merge(n,F,P)
    assert len(W.outputs)==1
    log=[]
    H=mixed(n,F,37)
    J=linear_chart(n,F,37)
    C=[[polar(J[10*i+4*j+k]) for k in range(4)]
       for i in range(t) for j in (0,1)]
    W=merge(n,H,C,log=log)
    assert len(W.outputs)==1
    x=sample(n,H,W,Random(36).getrandbits)
    assert x is not None
    print("mixed",n,len(W.outputs),log[0][:2],x,flush=True)
    if t<=3:
        G=mixed(n,source(t,True)[1],37)
        W=merge(n,G,C)
        assert len(W.outputs)==2 and sample(n,G,W,Random(36).getrandbits) is None


def line(t):
    # One link for every pair, but neither local support flag contains
    # its restriction until the second local plane enters.
    orders=[]
    F=[]
    for i in range(2*t):
        a,b,c=[1<<(3*i+j) for j in range(3)]
        F.extend([{a|b},{b|c,c}])
        orders.append([{a|b},{b|c}])
    F.extend([{j<<(6*i) for j in (1,4,8,32)} for i in range(t)])
    return 6*t,F,orders


def tight():
    n,F,O=line(1)
    costs=Counter()
    for P in permutations(O[0]):
        for Q in permutations(O[1]):
            for L in shuffles([P,Q]):
                costs[count(n,F,L)]+=1
    assert costs=={1:24}
    for t in range(1,5):
        n,F,O=line(t)
        assert merge(n,F,O,t-1) is None
        assert len(merge(n,F,O,t).outputs)==t
    print("unavoidable",costs,flush=True)


def equal_normals(k):
    P=[{3<<(2*i)} for i in range(k)]
    F=P+[{1,1<<(2*i)} for i in range(1,k)]
    odd={0}|{2<<(2*i) for i in range(k)}
    assert first(2*k,F+[odd]) is None
    for T in permutations(P):
        assert count(2*k,F,T)==0
        assert count(2*k,F+[odd],T)==1


def bad():
    for t in (1,2,3):
        n,F=source(t)
        orders=[[P[i] for i in (2,0,1,3)] for P in given(t)]
        assert count(n,F,sum(orders,[]))==t+1
        if t==1:
            for coupled in (0,1):
                H=F if coupled else F[:-1]
                charges=Counter(count(n,H,L) for L in shuffles(orders))
                assert charges=={1+coupled:10,2+coupled:60}
                W=merge(n,H,orders,None)
                assert len(W.outputs)==1+coupled
                print("adverse local choice",coupled,charges,flush=True)


def all_fixed():
    # Use literal vectors satisfying the two crossing equations as
    # annihilators of the current prefix in the quotient calculation.
    orders=given(1)
    F=pair(0)
    rows=sum(orders,[])
    table=[0]*8
    U=0
    for z in range(1<<12):
        if ((z&517).bit_count()|(z&328).bit_count())&1:
            continue
        U|=1<<z
        for j,M in enumerate((3,6,24,32,192,384,1536,2048)):
            if j in (3,7):
                if (z&M) or (z&(12 if j==3 else 768)).bit_count()%2:
                    continue
            elif z&M:
                continue
            table[j]|=1<<z
    local=[[T for T in permutations(range(4*i,4*i+4))
            if count(12,one(i),[rows[j] for j in T])==0] for i in range(2)]
    costs=Counter()
    total=Counter()
    for T in local[0]:
        for S in local[1]:
            charges=[]
            for L in shuffles([T,S]):
                Z=U
                price=0
                for j in L:
                    price+=int((Z&table[j])==Z)
                    Z&=table[j]
                charges.append(price)
            a,b=[rows[j] for j in T],[rows[j] for j in S]
            W=merge(12,F,[a,b],None)
            assert len(W.outputs)==min(charges)
            costs[min(charges)]+=1
            total.update(charges)
    assert costs=={1:212,0:112}
    assert total=={2:11936,1:9720,0:1024}
    print("all fixed",costs,total,flush=True)


if __name__=="__main__":
    one_pair()
    all_fixed()
    tight()
    for k in (2,3,5):
        equal_normals(k)
    bad()
    for t in (1,2,3,8):
        growing(t)
