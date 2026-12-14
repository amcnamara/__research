"""Thicker replacements without any equal rows of a cycle basis.

Distinguish the direct plane search from the previous series-class shortcut.
"""
from itertools import combinations
from random import Random

from checking_two_unmarked_directions_on_long_choice_paths import (
    differences,separate)
from separating_a_hidden_plane_by_the_rank_between_choice_columns import (
    basis,projections,quotient,solver)


def trial(L):
    n=14
    M=[]
    for x in differences(separate(6)):
        layer=[0]
        for j in range(1,L+1):
            new=[x] if j==L else [1<<n,2<<n]
            if j<L:
                n+=2
            for v in layer:
                for w in new:
                    M.append([0,v^w,1<<n])
                    n+=1
            layer=new
    # Only the public test changes coordinates, no hidden endpoints used in cuts.
    D=differences(M)
    rng=Random(313)
    for _ in range(5):
        order=list(range(n))
        rng.shuffle(order)
        def shear(x):
            for i,j in zip(order,order[1:]):
                if x>>i&1:
                    x^=1<<j
            return x
        D=list(map(shear,D))
        M=[list(map(shear,X)) for X in M]
        if _==0:
            expected=[1,2]
        expected=list(map(shear,expected))
    S=set(D)
    T=[(a,b,a^b) for a,b in combinations(sorted(S),2) if b<a^b and a^b in S]
    assert len(T)==len(M)
    # The private tip vanishes in the rest. Each step belongs to an even cycle.
    E=[x for _,x,y in M]
    ren=solver(E)[1]
    def signature(j):
        return sum(((v>>j)&1)<<i for i,v in enumerate(ren))
    keys=set(map(signature,range(len(E))))
    assert 0 not in keys and len(keys)==len(E)
    assert not any(x^p in S for p in expected+[expected[0]^expected[1]] for x in [0]+D)
    W,_,log=next(projections(D,limit=256))
    assert all(quotient(x,W)==0 for x in expected)
    print(L,len(D),len(basis(D)),len(T),len(keys),log,flush=True)


if __name__=="__main__":
    for L in (3,4):
        trial(L)
