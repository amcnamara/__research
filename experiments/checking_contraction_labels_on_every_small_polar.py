"""Recover the proposed label set, then score it on every actual rank-two row."""
from random import Random

from keeping_quadratic_tests_out_of_the_recovered_guard_order import (
    add,basis,cover,data,polar,recover,simple_span,solve,solver,thin,units)
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from check_all_affine_moves_against_the_public_directions import answers
from reading_a_quadratic_test_on_mixed_one_guard_equations import terms
from separating_a_public_filter_by_cubic_pfaffian_consequences import five


def systems():
    rng=Random(367)
    for n in range(4,8):
        U=units(n)
        for h in range(1,4):
            for j in range(12):
                F=[]
                for i in range(n-1):
                    g={U[i+1]}^{a for a in U[i+2:]+[0] if rng.randrange(2)}
                    F.append({U[i]|x for x in g})
                F.extend({t for t in [0]+U if rng.randrange(2)} for _ in range(j%3))
                F.extend({t for t in terms(n,2) if rng.randrange(2)} for _ in range(h))
                yield n,h,mixed(n,F,101+j)


def polar_truth(n,f):
    # All values of the linear maps on coordinate vectors, by evaluation.
    U=units(n)
    R=set([0])
    for a in U:
        x=sum(b for b in U if a!=b and (a|b) in f)
        R.update({v^x for v in R})
    return R-{0}


def exercise(n,F,h,rng):
    S=thin(n,[polar(f) for f in F])
    trace=[]
    C=simple_span(n,S,h,trace)
    assert C is not None
    labels=set(cover(n,C,len(C)-max(len(S)-h,0),trace))
    total=0
    _,word,_=data(n,F)
    pre,dep=solver([word(f) for f in C])
    assert not dep
    for z in range(1,1<<len(S)):
        f=add(S,z)
        images=polar_truth(n,f)
        if len(images)==3:
            assert pre(word(f)) is not None and labels.intersection(images)
            total+=1
    assert all(len(polar_truth(n,f))==3 for f in C)
    result=recover(n,F,extras=h)
    assert result is not None
    keep,_,Q=result
    output=[word(f) for f in keep+Q]
    assert len(Q)<=h
    assert len(basis(output))==len(basis(output+[word(f) for f in F]))
    verdict,x,_=solve(n,F,extras=h,draw=rng.getrandbits)
    X=answers(n,F)
    assert verdict!="outside" and (x is None or x in X)
    return (1,total,any(t[0]=="higher" for t in trace),any(t[0]=="projection" for t in trace),
            bool(X),x is not None)


if __name__=="__main__":
    rng=Random(7)
    for bad in (False,True):
        F=five(bad)
        st,x,log=solve(5,F,draw=Random(7).getrandbits)
        assert log[0]==("higher",3) and (st=="miss")==bad
        print("cubic",st,x,len(answers(5,F)))
    by_budget={h:[] for h in (1,2,3)}
    for n,h,F in systems():
        by_budget[h].append(exercise(n,F,h,rng))
    for h,entries in by_budget.items():
        print("budget",h,list(map(sum,zip(*entries))))
