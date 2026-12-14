"""The two signings share equations. No solver gets an order or a readout."""
from check_all_affine_moves_against_the_public_directions import answers
from check_public_translations_after_resolving_flag_values import controls,encode
from choosing_a_public_normal_before_solving_for_the_translation import solve as nested
from exposing_private_odd_blocks_from_mixed_quadratics import solve as odd
from filtering_a_hidden_binary_system_by_one_more_quadratic import filtered
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import decide
from reading_a_quadratic_test_on_mixed_one_guard_equations import (
    acquire,choose,propose,read,solve,split,units)
from reading_switch_witnesses_at_the_actual_public_address_rows import Field,Selector,probe
from repairing_private_pairs_on_a_common_quadratic_space import mixed,solve as private
from returning_one_public_word_after_retracting_dependent_products import calls,packet
from transporting_readouts_under_public_affine_retractions import chain


def dag(k,rank_two=True):
    U=units(k+4)
    T=[{x|y for y in U[4:] if (y.bit_length()-4)%4!=i}
       for i,x in enumerate(U[:4])]
    T+=[{x|y for y in U[j+1:] if y.bit_length()!=j+3}
        for j,x in enumerate(U[4:-2],4)]
    return T+[{0,3,4} if rank_two else {0,3,12}]


def path(n,bad):
    U=units(n)
    T=[{x,x|2*x} for x in U[:-1]]
    Q={0,1|U[-1]}
    if bad:
        Q.add(1)
    return T+[Q]


def prior(n,F):
    result = (nested(n,F)[0],decide(n,F)[0],private(n,F)[0],odd(n,F)[0])
    assert result==("outside",)*4, result
    quick = split(n,F)
    if quick:
        R,g,_=quick
        assert filtered(n,R,g)[0] is None
    return result


def signed(sign,bad=False):
    n=10 if bad else 12
    G=mixed(n,path(n,True) if bad else dag(8),37)
    rows,mark=encode(n,G,sign,13,preserve=True)
    k,F,expand,gates,free=acquire(rows)
    assert k==n and not free and split(n,F) is None
    status,word,separation,trace=read(rows)
    X=answers(n,F)
    assert separation[1]=="support"
    if bad:
        assert not X and status=="zero" and not trace and word is None
        print("empty",sign,len(rows),gates,separation,flush=True)
        return
    x=solve(n,F)[1]
    assert prior(n,F) and x in X and expand(x)==word and len(trace)==n
    print("signed",sign,len(rows),gates,len(X),separation,x,mark,word[mark],flush=True)
    s=Selector(word,rows,sign)
    offset=2*len(word)
    assert s.variables[offset:offset+2]==bytes((1-sign,sign))
    probe(Field(s.Q),s)
    return s.variables[offset+1]


def comparisons():
    for n in (6,8,10,12):
        R,q=chain(n)
        old=choose(n,R,q)
        got=choose(n,R,q,propose)
        G=mixed(n,path(n,False),37)
        status,x,which,trace=solve(n,G)
        assert which[1]=="support" and split(n,G) is None
        assert status=="verified" and x==got[1] and set(answers(n,G))=={x}
        assert len(trace)==n and solve(n,mixed(n,path(n,True),37))[0]=="zero"
        print("chain",n,old[:2],len(old[2]),which,x)
        if n>=10:
            assert old[0]=="missing"
    for k in (4,6,8,10,12):
        n=k+4
        for small in (True,False):
            G=mixed(n,dag(k,small),37)
            status,x,which,trace=solve(n,G)
            assert status=="verified" and len(trace)==n
            assert which[1]==("support" if small else "polar")
            prior_status=prior(n,G) if (not small or k==8) else None
            print("guard",n,len(answers(n,G)),x,which,prior_status,flush=True)


if __name__=="__main__":
    controls()
    for sign in (0,1):
        signed(sign,True)
    forced=[signed(sign) for sign in (0,1)]
    calls(packet(),forced)
    comparisons()
