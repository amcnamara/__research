"""Exercise the submask proof, including a growing rank-two alternative.

The large example only exercises a designated difference space. Other
projections can solve the same input. The small census checks full descent.
"""
from random import Random
from collections import Counter
from check_all_affine_moves_against_the_public_directions import answers
from keeping_an_extra_test_live_on_mixed_quadratic_rows import (
    apply,basis,column,compressed,divide,evaluate,facets,factors,first,
    multiply,pack,sections,solve,terms,transversal)
from choosing_two_affine_factors_by_their_common_difference import units,add,thin
from recognizing_a_mixed_guard_span_with_one_extra_quadratic import recognize
from repairing_private_pairs_on_a_common_quadratic_space import mixed

def blocks(k):
    n=4+3*k
    x,c,a,b,*U=units(n)
    y,r,s=U[:k],U[k:2*k],U[2*k:]
    F=[{x|c},multiply({x,y[0]},{c,a}),multiply({x,y[1]},{c,b})]
    for i in range(k):
        F.extend([{y[i]|s[i],y[i]|r[i]}^({y[i]|y[i+1]} if i+1<k else set()),{r[i]|a},{s[i]|b}])
    return n,F


def wide(k):
    n,F=blocks(k)
    P=range(4,32,4)
    V=compressed(n,F,transversal(n,F,P))
    assert first(n,F) is None
    assert V==[1]+[(1<<(4+k+i))|(1<<(4+2*k+i)) for i in range(k)]
    C=column(F,1)
    assert C[:3]==[4,12,20] and not any(C[3:])
    def proj(C,b):
        return sum(1<<j for j,L in enumerate(C) if L&b)
    ranks=[len(basis(proj(column(F,v),b) for v in V)) for b in (4,8,16)]
    assert ranks==[1,k+1,k+1]
    m=proj(C,4)
    assert m==7
    labels=[]
    for i,f in enumerate(F):
        if (m>>i)&1:
            label,=[pack(g) for g in facets(n,f) if pack(g) in P]
            labels.append(label)
        else:
            labels.append(0)
    assert C==labels
    assert [proj(labels,b) for b in (8,16)]==[2,4]
    print("project",n,len(V),ranks,m,flush=True)
    if k==2:
        checks=[recognize(n,divide(F,j)[0]) is not None for j in range(1,8)]
        assert checks==[True]*6+[False]
        # Every moving element of the bad kernel fails factorization.
        bad=[z for z in range(1<<len(F)) if (z&7).bit_count()==2]
        assert all(factors(n,add(F,z)) is None for z in bad)
        A=mixed(n,F,21)
        status,x,trace=solve(n,A,width=0)
        assert status=="verified" and x in answers(n,A)
        print("kernels",checks,len(bad),x,trace[0],flush=True)


def census(h,n,count):
    rng=Random(617+h)
    variables=units(n)
    def form(L):
        return {x for x in [0]+list(L) if rng.randrange(2)}
    tests=Counter()
    for i in range(count):
        F=[multiply({x},form(variables[j+1:])) for j,x in enumerate(variables)]
        for _ in range(h):
            if i%2:
                F.append(multiply(form(variables),form(variables)))
            else:
                F.append({z for z in terms(n,2) if rng.randrange(2)})
        H=mixed(n,F,100*i+2)
        X=answers(n,H)
        status,x,trace=solve(n,H,width=0,hidden=h)
        if X:
            assert status=="verified" and x in X
        else:
            assert status=="empty" and x is None
        P,L=sections(n,H,h)
        Q=[add(H,u) for u in range(1<<len(H))]
        B=[f for f in Q if factors(n,f) is not None]
        assert len(P)==len(thin(n,B)) and len(P)+len(L)==len(thin(n,H))
        tests[status]+=1
        tests["codim-"+str(len(L))]+=1
        tests["recovered"]+=any(t[0]=="recovered" for t in trace)
    print("direct census",h,n,dict(sorted(tests.items())),flush=True)


if __name__=="__main__":
    for k in (2,3,14):
        wide(k)
    for h in range(1,5):
        census(h,4,64)
