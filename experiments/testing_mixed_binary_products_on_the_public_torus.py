"""Check graph recovery from signed clauses, and compare closed multiplication."""

from itertools import combinations
from random import Random
from affine_switches_in_a_public_monomial_order import mix
from centroid_factors_of_refactored_sat_joins import centroid_factors
from closed_public_products_below_the_last_degree import search, evaluate
from hidden_binary_literals_in_a_public_quadratic_span import (
    acquire,decide,product,read)
from testing_public_signed_triples_without_a_complete_border import encode,polar


def torus(h,ok):
    # Row zero forces y0=0, column zero propagates from y0=0.
    for i in range(h):
        for j in range(h):
            a = h*i+j+1
            east = h*i+(j+1)%h+1
            south = h*((i+1)%h)+j+1
            if i==0 and j<h-1:
                yield -a,east
            else:
                yield -a,-east
            if j!=0:
                yield -a,-south
            elif i==0:
                yield a,south
            elif i<h-1:
                yield -a,south
            else:
                yield -a,(-south if ok else south)


def disguise(n,clauses,seed):
    rng = Random(seed)
    forms = mix(n,rng)
    def encode_clause(a,b):
        x,y = forms[abs(a)-1],forms[abs(b)-1]
        u,v = x>>1,y>>1
        f = product(u,v)
        if (a<0)^(x&1):
            f ^= {z for z in powers(v)}
        if (b<0)^(y&1):
            f ^= {z for z in powers(u)}
        if ((a<0)^(x&1)) and ((b<0)^(y&1)):
            f ^= {0}
        return f
    def powers(x):
        return (1<<i for i in range(n) if x>>i&1)
    equations = [encode_clause(a,b) for a,b in clauses]
    for _ in range(3*len(equations)):
        i,j = rng.sample(range(len(equations)),2)
        equations[i] ^= equations[j]
    return equations,[x>>1 for x in forms]


def verify(n,clauses,seed,expected,center=False):
    eqs,forms = disguise(n,clauses,seed)
    outcome,word,info = decide(n,eqs)
    assert outcome==expected
    if outcome!="outside":
        assert sorted(info["forms"])==sorted(forms)
    if n<=12:
        truth = [i for i in range(1<<n) if all(not evaluate(f,i) for f in eqs)]
        if outcome=="verified":
            assert word in truth
        if outcome=="impossible":
            assert not truth
    assert search(n,2,eqs)[1]["closed"]==[]
    if center:
        def q(x):
            return sum(evaluate(f,x)<<i for i,f in enumerate(eqs))
        pieces = centroid_factors(n,len(eqs),q,polar_only=True)
        assert len(pieces)==1
    print(n,len(eqs),expected,info["dimension"],len(info["forms"]),center)
    return eqs


def run():
    for n in range(4,10):
        clauses = [(-i-1,-((i+1)%n)-1) for i in range(n)]
        verify(n,clauses,13+n,"outside" if n==4 else "verified",n<=7)
    for h in (5,6):
        for good in (True,False):
            expected = "verified" if good else "impossible"
            eqs = verify(h*h,list(torus(h,good)),3711,expected)
            if h==5:
                for sign in (0,1):
                    rows,_ = encode(h*h,eqs,sign,83+sign)
                    n,received,_,gates,_ = acquire(rows)
                    assert n==h*h and min(map(polar,received))>=4
                    status,w,info = read(rows)
                    assert status==expected
                    print("raw",sign,len(rows),len({abs(i) for r in rows for i in r}),gates,
                          status,info["dimension"])


if __name__=="__main__":
    run()
