"""Simultaneous contraction, signed witnesses and two live exterior equations."""
from random import Random

from acquiring_an_order_before_mixed_affine_readouts import multiply
from checking_the_readout_after_recovering_mixed_polar_families import (
    Field,Selector,acquire,calls,controls,encode,mixed,packet,probe)
from cutting_several_global_quadratics_out_of_hidden_components import (
    add,cuts,kernel,ordered,plane,polar,read,recover,simple_span,thin,values)
from guard_witness_lists_on_a_tree_of_permission_cuts import (
    suffix_tree,tree_filters)
from interleaving_polar_components_with_crossing_affine_equations import one
from removing_a_global_quadratic_before_local_guard_recovery import (
    divide,excess,split)


def coupled(t,separate=False,tails=False,negative=False):
    assert t>=4
    n=6*t+2
    F=[f for j in range(t) for f in one(j)]
    Ms=[]
    for k in range(2):
        i=k if separate else 0
        M={(8 if not k else 2)<<(6*j) for j in range(2,t)}
        Ms.append(M)
        a=1<<(6*i)
        b=2<<(6*i)
        q=multiply({b},M)
        if tails:
            q^={(1<<k)<<(6*(k+2))}
        if not i and k:
            F[0]^=multiply({b},M)
        else:
            F[4*i]=multiply({b},{a}|M)
            F[4*i+1]^=q
        F+=[multiply({0,b},{1<<(n-2+k)}|M),q]
    if negative:
        assert not tails
        F+=[{0,2},Ms[0]^Ms[1]^{0}]
        if separate:
            F+=[{0,128}]
    return n,F


def signed(separate,negative,sign):
    n,F=coupled(4,separate,negative=negative)
    rows,mark=encode(n,mixed(n,F,37 if separate else 13),sign,14)
    d,H,expand,gates,free=acquire(rows)
    assert n==d and not free
    trace=[]
    R,C,Q,W=recover(d,H,bound=2,log=trace)
    assert len(Q)==2 and len(C)==4
    other,y=tree_filters(n,R,W,Q,suffix_tree(n))
    status,w,log=read(rows,bound=2,draw=Random(7).getrandbits)
    assert log==trace
    print("signed",separate,negative,sign,len(rows),gates,
          trace[0],trace[-1],status,other,y,flush=True)
    if negative:
        assert status=="miss" and other=="empty" and w is None
        return
    assert status==other=="verified" and not values(H,y)
    x=ordered(n,W,Q,Random(7).getrandbits)
    assert not values(H,x) and expand(x)==w
    for full in (expand(y),w):
        assert all(any(full[abs(l)]==int(l>0) for l in c) for c in rows)
    selector=Selector(w,rows,sign)
    offset=2*len(w)
    assert selector.variables[offset:offset+2]==bytes((1-sign,sign))
    print("source",x,y,mark,w[mark],selector.Q,flush=True)
    probe(Field(selector.Q),selector)
    return selector.variables[offset+1]


def two_cuts():
    for separate in (False,True):
        n,F=coupled(6,separate,True)
        P=thin(n,[polar(f) for f in F])
        planes=list(map(plane,P))
        mask=201326640 if separate else 201326593
        first=divide(P,mask)[0]
        before=excess(n,P,split(n,P))
        after=excess(n,first,split(n,first))
        assert before==([10] if separate else [8,2])
        assert after==[9,2]
        lines=(2,128) if separate else (2,)
        target=(50331651,mask)
        probes=next(ds for labels,ds in cuts(n,planes,lines,(),6)
                    if labels==target)
        K=[add(P,z) for z in kernel(len(P),target)]
        sizes=excess(n,K,split(n,K))
        assert sizes==[2]*6
        print("together",n,lines,before,after,target,probes,sizes,flush=True)
    # A non-simple kernel is possible on a trial. Here its two simple
    # generators cannot span the surviving sum of two independent edges.
    P=[{17,5},{18,10},{17,18},{17},{48}]
    masks=(3,5)
    assert (masks,((0,3),)) in cuts(6,list(map(plane,P)),(),(0,1,2),6)
    K=[add(P,z) for z in kernel(len(P),masks)]
    assert K==[{5,10},{17},{48}]
    C=simple_span(6,K,3,[])
    assert C==K[1:]
    print("nonsimple",K,C,flush=True)


def tail_cost():
    for separate in (False,True):
        for tails in (False,True):
            n,F=coupled(4,separate,tails)
            G=mixed(n,F,37)
            log=[]
            R,C,Q,W=recover(n,G,bound=2,log=log)
            assert len(C)==4 and len(Q)==(2 if separate else 3+int(tails))
            x=ordered(n,W,Q,Random(7).getrandbits)
            assert x is not None and not values(G,x)
            print("lift",separate,tails,log[0],log[-1],x,flush=True)


if __name__=="__main__":
    controls()
    two_cuts()
    forced=[]
    for separate in (False,True):
        for negative in (False,True):
            for sign in (0,1):
                y=signed(separate,negative,sign)
                if not separate and not negative:
                    forced.append(y)
    calls(packet(),forced)
    tail_cost()
