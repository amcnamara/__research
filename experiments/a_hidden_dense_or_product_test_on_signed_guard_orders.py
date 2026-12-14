"""Two positive cosets and a contradictory extra product on the same base."""
from itertools import combinations
from random import Random

from acquiring_an_order_before_mixed_affine_readouts import (
    multiply,polar,solve as old,thin,units,values)
from checking_the_readout_after_recovering_mixed_polar_families import (
    Field,Selector,acquire,answers,calls,controls,encode,growing,mixed,packet,probe)
from keeping_quadratic_tests_out_of_the_recovered_guard_order import (
    read,recover,solve)
from ordered_activities_from_guard_signatures import representatives


def more(t,kind):
    n,F=growing(t)
    U=units(n)
    if kind=="dense":
        q={a|b for a,b in combinations(U,2)}
    elif kind=="product":
        q=multiply({U[0],U[2]},{U[5],U[7]})
    elif kind=="forbidden":
        q=multiply(F[10]^{0},F[11]^{0})
    else:
        raise ValueError
    return n,F+[q]


def mass(t,kind):
    n,F=more(t,kind)
    _,base=growing(0)
    X=answers(11,base)
    if t:
        assert t==1 and sum(x<1024 for x in X)==4
        X=[x|(y<<11) for y in range(2048) if y.bit_count()%2 for x in X if x<1024]
    count=sum(not values(F,x) for x in X)
    print("direct",n,kind,len(X),count,flush=True)
    assert count=={"dense":[4,2080],"product":[9,4096],"forbidden":[0,0]}[kind][t]


def signed(t,kind,sign):
    n,F=more(t,kind)
    R=mixed(n,F,37)
    assert len(thin(n,[polar(f) for f in R]))==n
    rows,mark=encode(n,R,sign,14)
    d,H,expand,gates,free=acquire(rows)
    assert d==n and not free
    assert old(n,H,max_jumps=1,draw=Random(7).getrandbits)[0]=="outside"
    status,w,log=read(rows,draw=Random(7).getrandbits)
    keep,W,Q=recover(n,H)
    assert len(Q)==1
    states=[]
    tape=representatives(n,keep,W,log=states)
    assert tape is not None
    hits=[x for x in tape if not values(Q,x)]
    width=max(width for width,_ in states)
    print("order",n,kind,sign,len(rows),gates,log[-1],
          len(tape),len(hits),width,status,flush=True)
    if kind=="forbidden":
        assert not hits and status=="miss" and w is None
        return
    assert status=="verified" and hits
    x=solve(n,H,draw=Random(7).getrandbits)[1]
    assert expand(x)==w
    selector=Selector(w,rows,sign)
    offset=2*len(w)
    assert selector.variables[offset:offset+2]==bytes((1-sign,sign))
    print("hit",x,hits[0],mark,w[mark],selector.Q,flush=True)
    probe(Field(selector.Q),selector)
    return selector.variables[offset+1]


if __name__=="__main__":
    controls()
    forced=[]
    for t in (0,1):
        for kind in ("dense","product","forbidden"):
            mass(t,kind)
            for sign in (0,1):
                y=signed(t,kind,sign)
                if t==1 and kind=="dense":
                    forced.append(y)
    calls(packet(),forced)
