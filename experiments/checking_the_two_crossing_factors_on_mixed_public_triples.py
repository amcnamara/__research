"""Check the whole greedy chain on proper signed triples. No order supplied."""
from choosing_two_affine_factors_by_their_common_difference import (
    acquire,first,read,solve,units)
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from check_all_affine_moves_against_the_public_directions import answers
from check_public_translations_after_resolving_flag_values import controls,encode
from choosing_a_public_normal_before_solving_for_the_translation import solve as nested
from exposing_private_odd_blocks_from_mixed_quadratics import solve as odd
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import decide
from repairing_private_pairs_on_a_common_quadratic_space import solve as private
from random import Random
from reading_switch_witnesses_at_the_actual_public_address_rows import Field,Selector,probe
from returning_one_public_word_after_retracting_dependent_products import calls,packet



def dag(n,seed):
    rng=Random(seed)
    U=units(n)
    R=[{x|y for y in U[j+1:] if rng.randrange(2)}^({x} if rng.randrange(2) else set()) for j,x in enumerate(U[:-1])]
    def form(bits):
        return {x for x in [0]+bits if rng.randrange(2)}
    a,b=form(U[1:])^{1},form(U[1:])
    Q=set()
    for x in a:
        for y in b:Q^={x|y}
    return [f for f in R+[Q] if f]


def hanging(k,negative=False):
    n=8+k
    G=dag(8,139)
    if negative:
        # Force bits in the leading pair to zero and demand that one is set.
        G=G[2:-1]+[{1},{2},{0,1,2,3}]
    return n,G+[{1|(1<<j)} for j in range(8,n)]
def prior(n,F):
    return nested(n,F)[0],decide(n,F)[0],private(n,F)[0],odd(n,F)[0]


def signed(k,negative,sign):
    n,F=hanging(k,negative)
    assert first(8,dag(8,139)) is None
    G=mixed(n,F,37)
    rows,mark=encode(n,G,sign,13,preserve=True)
    d,H,expand,gates,free=acquire(rows)
    assert d==n and not free
    status,word,log=read(rows,certify=True)
    X=answers(n,H)
    if negative:
        assert status=="empty" and word is None and not X
        print("empty",n,sign,len(rows),gates,flush=True)
        return
    assert status=="verified" and len(X)==25*(1<<k)+12
    assert sum(t[0]=="rank1" for t in log)==k
    assert all(t[3]==1 for t in log if t[0]=="rank2")
    x=solve(n,H,certify=True)[1]
    assert x in X and expand(x)==word and prior(n,H)==("outside",)*4
    s=Selector(word,rows,sign)
    offset=2*len(word)
    assert s.variables[offset:offset+2]==bytes((1-sign,sign))
    print("yes",n,sign,len(rows),gates,len(X),x,mark,word[mark],log,flush=True)
    probe(Field(s.Q),s)
    return s.variables[offset+1]


if __name__=="__main__":
    controls()
    forced=[]
    for k in (0,2,4):
        for sign in (0,1):
            signed(k,True,sign)
            y=signed(k,False,sign)
            if k==4:
                forced.append(y)
    calls(packet(),forced)
