"""Integer coefficient checks on a recovered deficient cut.

No arithmetic gates are added. Each product is expanded on the live
incidences. The number of factors is at most the stated coefficient cap.
"""
from collections import Counter
from itertools import combinations,product
from math import comb
from random import Random

from importing_individual_totals_on_a_signed_cubic_colour_pin import (
    enlarged,old,transformed,printed_rows,RainbowSource,requested_index,cuts,duads)


def charged_side(rows,paid,j):
    # First contributions of all incidence subsets with no collision.
    # Then replace paid row sums by one via a telescoping product.
    before = Counter()
    after = Counter()
    charges = 0
    for I in combinations(rows,j):
        assert all(rows[i] for i in I)
        for e in product(*(rows[i] for i in I)):
            before[tuple(sorted(e))] += 1
        remaining = list(I)
        for i in I:
            if i not in paid:
                continue
            remaining.remove(i)
            for ids in product(*(rows[t] for t in remaining)):
                assert 1+len(ids)<=j
                charges += 1
        for e in product(*(rows[i] for i in remaining)):
            after[tuple(sorted(e))] += 1
    return before,after,charges


def actual(M,key,h,u,all_subsets):
    T = M.triples
    a = requested_index(M,key)
    m,x,b,X,Z = next(row for row in cuts(M,key)
                     if T[a][2] in row[4] and T[a][row[1]] not in row[3])
    assert m==h and T[b][x] in X and T[b][2] not in Z
    assert T[a][1-x]==T[b][1-x]
    # Pin a=1, b=0 by the other pure shore. Competitors of a die in Z.
    fixed = {e for e,t in enumerate(T) if t[2]==T[a][2]}|{b}
    keep = [e for e,t in enumerate(T) if t[x] in X and e not in fixed]
    left = {i:[e for e in keep if T[e][x]==i] for i in X}
    right = {i:[e for e in keep if T[e][2]==i] for i in Z-{T[a][2]}}
    assert all(left.values()) and all(right.values())
    assert set(keep)=={e for e,t in enumerate(T) if t[2] in right}
    caps = 0
    checks = 0
    for omitted in combinations(right,u):
        paid = set(right)-set(omitted)
        k = len(paid)
        assert k==h-u-1
        values = []
        for j in range(u+2):
            A,Xj,p = charged_side(left,X,j)
            B,Zj,q = charged_side(right,paid,j)
            # Both expansions equal the same coefficient modulo pair multiples.
            for row,pol in ((x,A),(2,B)):
                for J in combinations(keep,j):
                    assert pol[tuple(J)]==int(len({T[e][row] for e in J})==j)
            assert Xj==Counter({():comb(h,j)})
            rhs = comb(h,j)
            expected = Counter()
            for l in range(min(j,u)+1):
                for I in combinations(omitted,l):
                    for ids in product(*(right[t] for t in I)):
                        expected[tuple(sorted(ids))] += comb(k,j-l)
                if l<j:
                    rhs -= comb(k,j-l)*values[l]
            assert Zj==expected
            assert rhs==comb(h-k,j)
            values.append(rhs)
            caps = max(caps,j)
            checks += p+q
        assert values[-1]==1 and len(right)-len(paid)<caps
        if not all_subsets:
            break
    return caps,k,checks


if __name__=='__main__':
    for h in (5,15):
        T,a,b = enlarged(duads() if h==15 else old.pattern(h))
        for seed in (37,38):
            C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
            M = RainbowSource(C)
            for u in range(4 if h==5 else 3):
                print(h,seed,u,actual(M,K[3*a+1],h,u,h==5),flush=True)
