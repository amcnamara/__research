"""Projected paths and groups with many new affine links between two pieces."""
from random import Random

from acquiring_an_order_before_mixed_affine_readouts import multiply
from checking_the_readout_after_recovering_mixed_polar_families import (
    Field,Selector,acquire,calls,controls,encode,mixed,packet,probe)
from recovering_independent_polar_components_from_mixed_rows import solve as old
from recovering_locally_restricted_guard_spaces_from_public_rows import (
    finest,polar,read,solve,thin,units,values)


def triangles(t,negative=False):
    # Each path ab,bc,cd was pinned at d=a.
    F=[{m<<(3*i)} for i in range(t) for m in (3,6,5)]
    F.append({0}|{1<<(3*i) for i in range(t)})
    if negative:
        F.extend({0,k,8*k} for k in (1,2,4))
    return 3*t,F


def paired(t,s):
    width=4+6*s
    F=[]
    for j in range(t):
        U=[1<<(j*width+i) for i in range(width)]
        a,b,c,d=U[:4]
        F.extend([{a|b},{b|c},{c|a}])
        for i in range(s):
            u,v,x,y,p,q=U[4+i*6:10+i*6]
            F.extend([{x|u},{p|u,p|a},{y|v},{q|v,q|d},{u,v}])
    F.append({0,32,32<<width})
    return width*t,F


def prior(s):
    # One component before pinning h=a. The private affine direction is h+a.
    n=4+6*s
    a,b,c,d=units(4)
    h=1<<n
    F=[{h|b},{b|c},{c|a}]
    for i in range(s):
        u,v,x,y,p,q=units(n)[4+i*6:10+i*6]
        F.extend([{x|u},{p|u,p|a},{y|v},{q|v,q|d},
                  multiply({u,v},{0,h,a}),multiply({u},{h,a})])
    P=thin(n+1,[polar(f) for f in F])
    assert n+1-len(P)==2 and len(finest(n+1,P))==1
    H=[{m for m in f if m<h} ^ {a|(m^h) for m in f if m&h} for f in F]
    _,J=paired(2,s)
    assert [f for f in H if f]==J[:3+5*s]


def growing():
    for t in (2,3,4,8,12):
        n,F=triangles(t)
        R=mixed(n,F,37)
        assert old(n,R,max_jumps=2,draw=Random(7).getrandbits)[0]=="outside"
        status,x,log=solve(n,R,draw=Random(7).getrandbits)
        assert status=="verified" and ("links",1,0) in log
        assert ("clusters",((3,1),)*t) in log
        mass=(4**t-2**t)//2
        if t<=4:
            assert mass==sum(not values(R,u) for u in range(1<<n))
        print("cycle",n,mass,x,log[-1],flush=True)
    for s in (2,3):
        prior(s)
        n,F=paired(2,s)
        status,x,log=solve(n,mixed(n,F,37),draw=Random(7).getrandbits)
        assert status=="verified" and ("links",1,0) in log
        assert [v[1] for v in log if v[0]=="join" and v[-1]]==[s,s]
        assert ("clusters",((n//2,1),)*2) in log
        print("pairs",n,x,log[:3],flush=True)


def signed(n,F,sign,negative):
    R=mixed(n,F,37)
    rows,mark=encode(n,R,sign,14)
    d,H,expand,gates,free=acquire(rows)
    assert d==n and not free
    status,w,log=read(rows,draw=Random(7).getrandbits)
    print("signed",n,sign,len(rows),gates,status,log[0],
          [v for v in log if v[0]=="links"],flush=True)
    if n<=12:
        X=[x for x in range(1<<n) if not values(H,x)]
        assert len(X)==(0 if negative else 120)
    if negative:
        assert status=="miss" and w is None
        return
    assert status=="verified"
    x=solve(n,H,draw=Random(7).getrandbits)[1]
    assert expand(x)==w
    s=Selector(w,rows,sign)
    offset=2*len(w)
    assert s.variables[offset:offset+2]==bytes((1-sign,sign))
    print("word",x,mark,w[mark],flush=True)
    probe(Field(s.Q),s)
    return s.variables[offset+1]


if __name__=="__main__":
    controls()
    growing()
    forced=[]
    for sign in (0,1):
        forced.append(signed(*triangles(4),sign,False))
        signed(*triangles(4,True),sign,True)
        signed(*paired(2,2),sign,False)
    calls(packet(),forced)
