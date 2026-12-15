"""Encode sparse SAT and its exact lift factor on a compact positive pin."""
from functools import reduce
from itertools import product
from math import factorial
from operator import xor

from mixing_the_slot_primaries_through_a_frozen_hub import fixture
from check_joint_mixed_requests_on_physical_signed_words import live,counts,Trial


def groups(n,formula):
    G = [[{i:b} for b in (0,1)] for i in range(1,n+1)]
    for clause in formula:
        J = sorted(set(map(abs,clause)))
        assert all(1<=j<=n for j in J) and len(J)<=3
        rows = [dict(zip(J,x)) for x in product((0,1),repeat=len(J))]
        G.append([z for z in rows if any(z[abs(i)]==(i>0) for i in clause)])
    return G


def demands(n,formula,s,keys,L):
    G = groups(n,formula)
    q = len(G)
    assert q<=s and sum(map(len,G))<=s-1
    # Encode an affine function by a set of physical names and optional 0.
    def marked(r):
        bits = reduce(xor,L[(6+r)*(s+4):(6+r)*(s+4)+q],0)
        lights = [x for i,x in enumerate(keys) if bits&(2<<i)]
        return set(map(abs,lights))|({0} if (bits^sum(x<0 for x in lights))&1 else set())
    Q = []
    col = {}
    r = 0
    for i,g in enumerate(G):
        U = {0}
        for a in g:
            M = marked(r)
            U ^= M
            for j,m in a.items():
                col.setdefault((i,j),set())
                if m:
                    col[i,j] ^= M
            r += 1
        Q.append(U)
    for i,j in sorted(col):
        if i>=n:
            Q.append(col[i,j]^col[j-1,j])
    return [f-{0} for f in Q],sum(int(0 in f)<<i for i,f in enumerate(Q))


def check():
    for sign in (0,1):
        _,_,_,C,_,keys,L = fixture(s=6,pin=1,sign=sign,kind='suffix')
        T = Trial(C)
        total,cols = live(T)
        for n,F,truth in [(1,[(1,),(1,)],1),(1,[(1,),(-1,)],0),
                          (1,[(1,-1)],2),(2,[],4)]:
            q = n+len(F)
            Q,target = demands(n,F,6,keys,L)
            expected = truth*24*factorial(q)*factorial(6-q)
            actual = counts(total,cols,Q)[target]
            assert actual==expected
            sol,word = T.joint(Q,target)
            assert sol==('verified' if truth else 'empty')
            print(sign,n,F,len(Q),actual,sol,flush=True)


if __name__=='__main__':
    check()
