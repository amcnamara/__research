"""Direct exterior multiplication, action equations and grouped menu checks."""
from itertools import combinations
from math import comb
from random import Random

from reading_a_paired_edge_after_the_last_label_parity import matching
from recovering_guarded_hole_menus_after_all_parities import transpose
from splitting_the_exterior_kernel_of_paired_slots import (
    apply,basis,centre,insert,projected,reduced,units)
from testing_red_matching_after_pairing_signed_slots import by_decision,scrambled,tiny


def random_rows(rng,n,r):
    return [rng.getrandbits(n) for _ in range(r)]


def relations():
    rng=Random(478)
    for n in range(1,66):
        for m in (n//2,n,n+6):
            R=random_rows(rng,n,m)
            S=reduced(R,n)
            assert len(S)==len(basis(S))==n-len(basis(R))
            assert all((x&v).bit_count()%2==0 for x in R for v in S)
    count=0
    for n in range(4,9):
        for _ in range(24):
            m=rng.randrange(3,11)
            P=[{a|b for a,b in combinations(units(n),2) if rng.randrange(2)} for i in range(m)]
            A=projected(n,P,units(n))
            R=[]
            for i,j in combinations(range(m),2):
                w=0
                for x in P[i]:
                    for y in P[j]:
                        if not x&y:
                            w^=1<<(x|y)
                R.append(w)
            assert len(basis(R))+len(A)==comb(m,2)
            for Q in A:
                assert apply(R,sum(((Q[j]>>i)&1)<<k
                               for k,(i,j) in enumerate(combinations(range(m),2))))==0
            T=centre(m,A,random_rows(rng,m,4)+units(m))
            if T is None:
                assert len(basis(sum(A,[])))<m
                continue
            count+=1
            rows={}
            for Q in A:
                for j in range(m):
                    insert(rows,Q[j]<<(m*j))
                    for i in range(j):
                        insert(rows,(Q[j]<<(m*i))|(Q[i]<<(m*j)))
            H=[sum(c<<(m*j) for j,c in enumerate(transpose(m,M))) for M in T]
            assert len(basis(H))==len(T)==m*m-len(rows)
            assert all((x&v).bit_count()%2==0 for x in rows.values() for v in H)
    print("packed",195,"wedges",120,"nondegenerate actions",count)


def trials():
    rng=Random(967)
    tally=[0,0]
    orders=list(combinations(range(4),2))
    for red in combinations(range(6),3):
        M=[]
        # The common origin and two common nonzero spares.
        shared=[0,16,32]
        R=[64<<i for i in range(6)]
        B=[4096<<i for i in range(6)]
        for j,(a,b) in enumerate(orders):
            A=shared+(R if j in red else B)
            M.append({0,1<<a,1<<b,(1<<a)|(1<<b)}|{x^y for x,y in combinations(A,2)})
        for k in range(3):
            y=15+sum(R[2*k:])+sum(B[4-2*k:])
            good=any((int(i in red)+int(5-i in red))==k for i in range(3))
            for _ in range(5):
                U,z=scrambled(M,y,rng)
                U[0]={x^z for x in U[0]}
                D=[{x:j<<(6*i) for j,x in enumerate(sorted(A))} for i,A in enumerate(U)]
                E,l,h,lift=matching(D,[])
                st,J=by_decision(tiny)(E,l,h,[])
                assert st==("verified" if good else "empty")
                if good:
                    t=lift(J)
                    q=0
                    for i,X in enumerate(U):
                        q^=sorted(X)[(t>>(6*i))&63]
                    assert q==0
                tally[good]+=1
    print("grouped absent and present",tally)


if __name__=="__main__":
    relations()
    trials()
