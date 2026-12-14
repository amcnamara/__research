"""Signed sources with global factors, dense tests and a hidden shared normal."""
from itertools import combinations
from random import Random

from acquiring_an_order_before_mixed_affine_readouts import (
    multiply,plane,polar,thin,units,values)
from checking_the_readout_after_recovering_mixed_polar_families import (
    Field,Selector,acquire,calls,controls,encode,mixed,packet,probe)
from combining_supplied_guard_orders_without_interleaving import combine
from interleaving_polar_components_with_crossing_affine_equations import source
from recovering_independent_polar_components_from_mixed_rows import split
from removing_a_global_quadratic_before_local_guard_recovery import (
    candidates,divide,excess,ordered,read,recover,simple_span)


def example(t,kind):
    n,F=source(t)
    L={1<<(6*j) for j in range(2*t)}
    M={32<<(6*j) for j in range(2*t)}
    if kind=="product":
        q=multiply(L,M)
    elif kind=="dense":
        q={a|b for a,b in combinations(units(n),2)}
    elif kind=="forbidden":
        links=lambda i:{0}|set.union(*F[i:10*t:10])
        q=multiply(links(8),links(9))
    elif kind=="shared":
        q=multiply({2},{8<<(6*j) for j in range(1,2*t)})
        F[1]^=q
    else:
        raise ValueError
    return n,F+[q]


def shared(t):
    n,F=example(t,"shared")
    P=thin(n,[polar(f) for f in F])
    assert all(map(plane,P))
    lev={}
    for mask,kind,_ in candidates(n,P,[]):
        B=divide(P,mask)[0] if mask else P
        Z=split(n,B)
        lev.setdefault(kind,[]).append(max(excess(n,B,Z)))
    log=[]
    keep,charts,Q,W=recover(n,F,log=log)
    x=ordered(n,W,Q,Random(7).getrandbits)
    assert x is not None and not values(F,x)
    assert min(lev["omit"])>=4*t-2 and len(lev["omit"])==8*t+1
    assert lev["span"]==[4*t-1] and lev["star"]==[2]
    assert log[0][2]=="star" and log[0][4].bit_count()==2
    print("star",n,x,log[0],min(lev["omit"]),max(lev["omit"]),log[-1],flush=True)


def signed(kind,sign):
    n,F=example(2,kind)
    R=mixed(n,F,37)
    rows,mark=encode(n,R,sign,14)
    d,H,expand,gates,free=acquire(rows)
    assert d==n and not free
    polars=simple_span(n,thin(n,[polar(f) for f in H]),1,[])
    before=tuple(map(len,split(n,polars)))
    status,w,log=read(rows,draw=Random(7).getrandbits)
    keep,charts,Q,W=recover(n,H)
    assert len(Q)==1
    peak=[]
    tapes=combine(n,keep,charts,log=peak)
    assert tapes is not None
    hits=[x for x in tapes if not values(Q,x)]
    for x in hits:
        assert not values(H,x)
        full=expand(x)
        assert all(any(full[abs(l)]==int(l>0) for l in c) for c in rows)
    print(kind,sign,len(rows),gates,before,log[:2],log[-1],
          max(s for s,_ in peak),len(tapes),len(hits),status,flush=True)
    if kind=="forbidden":
        assert not hits and status=="miss" and w is None
        return
    assert hits and status=="verified"
    x=ordered(n,W,Q,Random(7).getrandbits)
    assert expand(x)==w
    selector=Selector(w,rows,sign)
    offset=2*len(w)
    assert selector.variables[offset:offset+2]==bytes((1-sign,sign))
    print("hit",x,hits[0],mark,w[mark],selector.Q,flush=True)
    probe(Field(selector.Q),selector)
    return selector.variables[offset+1]


if __name__=="__main__":
    controls()
    for t in (4,5,6):
        shared(t)
    forced=[]
    for kind in ("product","dense","forbidden"):
        for sign in (0,1):
            y=signed(kind,sign)
            if kind=="product":
                forced.append(y)
    calls(packet(),forced)
