"""Hidden groups, a spurious link, a quadratic bridge and two signed shifts."""
from random import Random

from recovering_independent_polar_components_from_mixed_rows import (
    acquire,read,recover,sample,solve,split)
from acquiring_an_order_before_mixed_affine_readouts import solve as old
from interleaving_polar_components_with_crossing_affine_equations import source
from check_all_affine_moves_against_the_public_directions import answers
from check_public_translations_after_resolving_flag_values import encode,controls
from reading_switch_witnesses_at_the_actual_public_address_rows import Field,Selector,probe
from returning_one_public_word_after_retracting_dependent_products import calls,packet
from repairing_private_pairs_on_a_common_quadratic_space import mixed


def adverse(k,bridge=False):
    R=[]
    for j in range(k):
        for f in [{3},{12},{17,20},{34,40},{16},{32}]:
            R.append({x<<(6*j) for x in f})
    R.append({0,*[1<<(6*j) for j in range(k)]})
    if bridge:R.append({(1<<1)|(1<<7)})
    return 6*k,R


def pieces():
    for k in (2,3,5):
        n,F=adverse(k)
        R=mixed(n,F,37)
        assert old(n,R,max_jumps=2)[0]=="outside"
        log=[]
        cert=recover(n,R,2,log)
        assert log==[("excess",(2,)*k)]+[(6,4,2,1)]*k
        x=sample(n,R,cert,Random(15).getrandbits)
        assert x is not None
        print("local",n,len(cert.tests),x,flush=True)
    n,F=adverse(2,True)
    R=mixed(n,F,37)
    assert list(map(len,split(n,R)))==[12]
    assert solve(n,R,max_jumps=2)[0]=="outside"
    assert len(answers(n,F))>0
    print("bridge",n,len(answers(n,F)))
    for t in (1,2,3):
        n,F=source(t)
        for corruption in (False,True) if t>=2 else (False,):
            R=mixed(n,F+([{1,4096}] if corruption else []),37)
            for join in (False,True) if not corruption else (True,):
                status,x,log=solve(n,R,max_jumps=4,join=join,draw=Random(7).getrandbits)
                if join:
                    assert log[0]==("excess",(2,)*(2*t))
                    assert sum(u[0]==12 for u in log)==t-2*int(corruption)
                    if corruption:
                        assert log[1][0]=="split again" and len(log[1][1])==4
                count=log[-1][1]
                assert status=="verified" and count==(4 if corruption else 1 if join else t+1)
                print("link",n,corruption,join,count,x,flush=True)


def signed(t,sign,negative):
    n,F=source(t,negative)
    rows,mark=encode(n,mixed(n,F,37),sign,14)
    d,H,expand,gates,free=acquire(rows)
    assert d==n and not free
    assert old(n,H,max_jumps=2)[0]=="outside"
    if t==1:
        assert len(answers(n,F))==len(answers(n,H))
    status,w,log=read(rows,max_jumps=4,draw=Random(7).getrandbits)
    assert log[0]==("excess",(2,)*(2*t))
    assert log[-1]==("tests",1+int(negative))
    if negative:
        assert status=="miss" and w is None
        print("contradictory charges",n,sign,len(rows),gates,log[-1],flush=True)
        return
    assert status=="verified"
    x=solve(n,H,max_jumps=4,draw=Random(7).getrandbits)[1]
    assert expand(x)==w
    selector=Selector(w,rows,sign)
    offset=2*len(w)
    assert selector.variables[offset:offset+2]==bytes((1-sign,sign))
    print("checked",n,sign,len(rows),gates,x,mark,w[mark],selector.Q,flush=True)
    probe(Field(selector.Q),selector)
    return selector.variables[offset+1]


if __name__=="__main__":
    controls()
    forced=[]
    for sign in (0,1):
        for t in (1,2):
            signed(t,sign,True)
            y=signed(t,sign,False)
        forced.append(y)
    pieces()
    calls(packet(),forced)
