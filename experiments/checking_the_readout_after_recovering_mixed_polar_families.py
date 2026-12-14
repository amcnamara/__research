"""Original signed input, source expansion and separate selector probes."""
from random import Random
from acquiring_an_order_before_mixed_affine_readouts import (
    acquire,multiply,read,solve,units)
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from check_all_affine_moves_against_the_public_directions import answers
from checking_the_two_crossing_factors_on_mixed_public_triples import prior
from check_public_translations_after_resolving_flag_values import encode,controls
from reading_switch_witnesses_at_the_actual_public_address_rows import Field,Selector,probe
from returning_one_public_word_after_retracting_dependent_products import calls,packet


def core(seed):
    U=units(11)
    rng=Random(seed)
    F=[multiply({u},{U[j+1]}^{a for a in U[j+2:]+[0] if rng.randrange(2)})
       for j,u in enumerate(U[:-1])]
    A=[{u}^{a for a in U[4:]+[0] if rng.randrange(2)} for u in U[:4]]
    return F+A


def growing(t,negative=False):
    n=11<<t
    F=core(14)
    if negative:
        F[10:12]=[{0,256},{0,512}]
    F.extend({1024|(1<<i)} for i in range(11,n))
    for j in range(t):
        F.append({0}|{1<<i for i in range(11+j,n,t)})
    return n,F


def trial(t,negative,sign):
    n,F=growing(t,negative)
    rows,mark=encode(n,mixed(n,F,37),sign,14,preserve=t==0 and not negative)
    d,H,expand,gates,free=acquire(rows)
    assert d==n and not free
    status,w,log=read(rows,draw=Random(7).getrandbits)
    assert log[0][:4]==("budget",n-1,n,1)
    tests=log[-1][1]
    assert tests==4+t-negative
    if negative:
        assert status=="miss" and w is None
        if t==0:
            assert not answers(n,H)
        print("known empty",n,len(rows),sign,gates,tests,status,flush=True)
        return
    assert status=="verified"
    if t==0:
        assert prior(n,H)==("outside",)*4
        assert len(answers(n,H))==12
    # Exact seed to log the primary integer, only after checking the source.
    x=solve(n,H,draw=Random(7).getrandbits)[1]
    assert expand(x)==w
    selector=Selector(w,rows,sign)
    offset=2*len(w)
    assert selector.variables[offset:offset+2]==bytes((1-sign,sign))
    print("verified",n,len(rows),sign,gates,tests,x,mark,w[mark],len(log)-2,flush=True)
    probe(Field(selector.Q),selector)
    return selector.variables[offset+1]


if __name__=="__main__":
    controls()
    X=answers(*growing(0))
    assert len(X)==12 and sum(x<1024 for x in X)==4
    forced=[]
    for s in (0,1):
        for t in (0,1):
            trial(t,True,s)
            y=trial(t,False,s)
        forced.append(y)
    calls(packet(),forced)
