"""Test projected hyperplanes from the actual signed triples.

Only scoring uses the hidden witness counts. The extra bit of the physical
selector is installed separately after the whole source word is validated.
"""
from choosing_two_affine_factors_by_their_common_difference import solve as prior_one
from recognizing_a_mixed_guard_span_with_one_extra_quadratic import recognize
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from checking_the_two_crossing_factors_on_mixed_public_triples import dag,prior
from check_all_affine_moves_against_the_public_directions import answers
from check_public_translations_after_resolving_flag_values import controls,encode
from reading_switch_witnesses_at_the_actual_public_address_rows import Field,Selector,probe
from returning_one_public_word_after_retracting_dependent_products import calls,packet
from keeping_an_extra_test_live_on_mixed_quadratic_rows import (
    acquire,divide,evaluate,first,ideal,joint,multiply,projected,read,sections,solve)
from four_bits_at_the_first_rank_three_guard import path,matched,direct


def hanging(k,negative=False):
    F=dag(8,139)+[{257},{0,257 if negative else 258}]
    return 9+k,F+[{1|(1<<i)} for i in range(9,9+k)]


def growing(k):
    F=dag(8,139)+[multiply({2,4,64,128},{0,4,8,32})]
    return 8+k,F+[{1|(1<<i)} for i in range(8,8+k)]


def signed(case,n,F,sign,count):
    rows,mark=encode(n,mixed(n,F,37),sign,13,preserve=True)
    d,H,expand,gates,free=acquire(rows)
    assert n==d and not free
    X=answers(n,H)
    assert len(X)==count
    status,word,trace=read(rows,width=0)
    if not X:
        assert status=="empty" and word is None
        print(case,n,sign,len(rows),gates,status,flush=True)
        return
    assert status=="verified"
    x,=[a for a in X if expand(a)==word]
    others=prior(n,H)
    assert prior_one(n,H)[0]=="outside"
    if case=="split":
        assert trace[0]==("split",9,9,1)
        assert [t[-1] for t in trace if t[0]=="one"]==[False,True]
    else:
        assert others==("outside",)*4
        assert sum(t[0]=="projection" for t in trace)==2
    if n<=8:
        assert recognize(n,H) is None
    if case=="path":
        assert direct(n,H)[1] in X
    s=Selector(word,rows,sign)
    offset=2*len(word)
    assert s.variables[offset:offset+2]==bytes((1-sign,sign))
    print(case,n,sign,len(rows),gates,count,x,mark,word[mark],others,trace,flush=True)
    probe(Field(s.Q),s)
    return s.variables[offset+1]


def lost_first():
    n,F=hanging(0)
    R,lost=sections(n,F)
    assert len(lost)==1 and first(n,R)==256
    X=answers(n,F)
    assert len(X)==9 and all(x&256 and x&2 and not x&1 for x in X)
    status,x,t=solve(n,F,width=0)
    assert x==258 and status=="verified" and t[1][-1] is False and t[2][-1] is True
    print("two factors",len(X),x,t,flush=True)


if __name__=="__main__":
    controls()
    lost_first()
    forced=[]
    for sign in (0,1):
        signed("split",*hanging(0),sign,9)
        signed("split",*hanging(0,True),sign,0)
        signed("flip",6,matched(False),sign,0)
        signed("path",8,path(8),sign,35)
        for k in (0,1,2):
            y=signed("growth",*growing(k),sign,19*(1<<k)+11)
        forced.append(y)
    calls(packet(),forced)
