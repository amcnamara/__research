"""Distinct public difference columns only. Stress the short line proposal."""
from functools import reduce
from itertools import combinations
from operator import xor
from random import Random

from checking_an_unmarked_parity_on_many_hidden_squares import squares
from recovering_a_hidden_parity_above_graphic_menu_differences import (
    project,realize,short,solver)


def subdivide(L):
    # Join the two endpoints of an old column by a path of length L.
    # Add a private vertex on each edge to make that edge a menu triangle.
    M,_=squares(3,0)
    old={a^b for X in M for a,b in combinations(X,2)}
    assert len(old)==18
    bits=7
    D=[]
    for end in sorted(old):
        prev=0
        for i in range(L):
            if i<L-1:
                next_vertex=1<<bits
                bits+=1
            else:
                next_vertex=end
            col=prev^next_vertex
            tip=1<<bits
            bits+=1
            D.extend([col,tip,col^tip])
            prev=next_vertex
    # Change the entire binary coordinate system, then discard the layout.
    rng=Random(37)
    rng.shuffle(D)
    D.append(1)
    for _ in range(18*bits):
        i,j=rng.sample(range(bits),2)
        D=[x^((x>>i&1)<<j) for x in D]
    return D[:-1],D[-1]


def recovered(D):
    # The line supported on a triangle and on its complement is the old edge.
    rows=set(D)
    triangles=[(a,b,a^b) for a,b in combinations(sorted(D),2)
               if b<a^b and a^b in rows]
    assert len(triangles)*3==len(D)
    E=[]
    for T in triangles:
        pre=solver(rows-set(T))[0]
        e,=[x for x in T if pre(x) is not None]
        E.append(e)
    # Equal rows in a dependency basis recover every series class.
    _,kernel=solver(E)
    grouped={}
    for i,x in enumerate(E):
        key=tuple(z>>i&1 for z in kernel)
        grouped[key]=grouped.get(key,0)^x
    W=list(grouped.values())
    assert len(W)==18
    for p in short(W):
        if realize({project(x,p) for x in D}-{0}) is not None:
            return p


if __name__=="__main__":
    for L in (2,3,5,9):
        D,p=subdivide(L)
        assert p not in short(D)
        assert realize(D) is None
        q=recovered(D)
        assert p==q
        print("series recovery",L,len(D),len(D)-len(solver(D)[1]),2*L)
