"""Independent finite comparisons for choosing origins and covering labels."""
from collections import Counter
from functools import reduce
from itertools import combinations,combinations_with_replacement,product
from operator import xor

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import mixed
from matching_the_affine_syndromes_of_hidden_choice_blocks import (
    match,roots,solve,values)


def independent(L):
    S={0}
    for a in L:
        if a in S:
            return False
        S.update([a^b for b in S])
    return True


def literal(M):
    return any(independent({a^b for X,a in zip(M,o) for b in X if a!=b})
               for o in product(*M))


def origins():
    small=[(0,)+T for k in range(4) for T in combinations(range(1,8),k)
           if independent(T)]
    counts=Counter()
    for i,B in enumerate(combinations_with_replacement(small,3)):
        M=[tuple(x^((i>>(3*j))&7) for x in T) for j,T in enumerate(B)]
        got=roots(M)
        assert (got is not None)==literal(M)
        counts[bool(got)]+=1
        if got is None:
            continue
        r,L=got
        Z=[{a^b for b in T} for T,a in zip(M,r)]
        assert independent(L) and all(0 in T for T in Z)
        assert set(L)==set().union(*Z)-{0}
        feasible={reduce(xor,X) for X in product(*Z)}
        for k in range(len(L)+1):
            for R in combinations(L,k):
                used,cut=match(Z,R)
                y=reduce(xor,R,0)
                if used is None:
                    D,N=cut
                    assert set(D)<=set(R)
                    assert set(N)=={j for j,T in enumerate(Z) if set(D)&T}
                    assert len(D)>len(N) and y not in feasible
                else:
                    assert y in feasible and y==reduce(xor,used)
                    assert all(a in T for a,T in zip(used,Z))
    print("rooted",len(small),counts)
    M=list(combinations((1,2,4,8),3))
    C=Counter(reduce(xor,X) for X in product(*M))
    assert roots(M) is None and not literal(M)
    assert len(C)==8 and C[0]==12 and C[15]==9
    print("four faces",C)


def sparse(B,y):
    A=[{0} if y>>i&1 else set() for i in range(3)]
    F=[]
    n=0
    for menu in B:
        U=[]
        for i in menu:
            U.append(1<<n)
            A[i].add(1<<n)
            n+=1
        F.extend({a|b for b in U[i+1:]} for i,a in enumerate(U[:-1]))
    return n,F+A


def blocks():
    triples=list(combinations(range(3),2))+[(0,1,2)]
    counts=Counter()
    for i,B in enumerate(product(triples,repeat=3)):
        for y in range(8):
            n,F=sparse(B,y)
            G=mixed(n,F,i+5)
            status,x,log=solve(n,G)
            w=any(not values(F,z) for z in range(1<<n))
            assert status==("verified" if w else "empty"),(i,B,y,w,status,log)
            assert not w or not values(G,x)
            counts[status]+=1
    assert counts=={"verified":500,"empty":12}
    print("sparse",counts)


if __name__=="__main__":
    origins()
    blocks()
