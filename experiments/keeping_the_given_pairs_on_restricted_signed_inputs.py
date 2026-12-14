"""Recheck the received clauses after transporting the supplied factor list."""
from random import Random
from acquiring_a_product_tree_from_the_paired_normal_spaces import recover
from one_missing_flag_in_every_signed_guard_component import (
    triangles, paired, mixed, encode, acquire, values, units, thin, multiply)
from repairing_private_pairs_on_a_common_quadratic_space import linear_chart
from retaining_product_pairs_through_private_linear_pins import (
    evaluate_pairs,balanced)


def supplied(t,s=0,negative=False,old=False):
    width=4+6*s if s else 3
    n=width*t
    P,E,T=[],[],[]
    for j in range(t):
        U=units(n)[width*j:width*(j+1)]
        a,b,c=U[:3]
        h=(1<<(n+j)) if old else a
        I=[]
        def chunk(*rows):
            I.append(balanced(tuple(range(len(P),len(P)+len(rows)))))
            P.extend(rows)
        if s:
            d=U[3]
            chunk(({h},{b}),({b},{c}),({c},{a}))
            for i in range(s):
                u,v,x,y,p,q=U[4+6*i:10+6*i]
                pin={h}^{a}
                chunk(({x},{u}),({p},{u,a}),({y},{v}),({q},{v,d}),
                      ({u,v},{0}^pin),({u},pin))
        else:
            chunk(({a},{b}),({b},{c}),({c},{h}))
        T.append(balanced(tuple(I)))
    if s:
        _,F=paired(t,s)
        E=[{0,32,32<<width}]
    else:
        _,F=triangles(t,negative)
        E=list(F[3*t:])
    if old:
        return n+t,P,[{1<<(j*width),1<<(n+j)} for j in range(t)],balanced(tuple(T))
    assert [f for a,b in P if (f:=multiply(a,b))]+E==F
    return n,P,E,balanced(tuple(T))


def profile(t,s):
    n,P,H,T=supplied(t,s,old=True)
    m,R,E,U=supplied(t,s)
    assert T==U
    def read(n,p,e):
        log=[]
        tag,W=evaluate_pairs(n,p,e,T,limit=256,log=log)
        assert tag=='verified'
        return [v[1] for v in log],max(v[2] for v in log),W[0]
    a=read(n,P,[])
    b=read(n,P,H)
    c=read(m,R,[])
    d=read(m,R,E)
    assert b[:2]==c[:2]
    assert all(j<=i+1 and k<=j+1 for i,j,k in zip(a[0],b[0],d[0]))
    print("ranks,keys",t,s,[(max(v[0]),v[1]) for v in (a,b,d)],"word",d[2],flush=True)


def signed(t,s,sign,negative=False):
    n,P,E,T=supplied(t,s,negative)
    _,F=paired(t,s) if s else triangles(t,negative)
    rows,_,primary=encode(n,mixed(n,F,37),sign,14,with_primary=True)
    m,H,expand,_,free=acquire(rows)
    assert n==m and not free
    names=sorted(map(abs,primary))
    forms=[{1<<names.index(abs(v))}^({0} if v<0 else set()) for v in primary]
    chart=linear_chart(n,[{u} for u in units(n)],37)
    def apply(G,f):
        r={0} if 0 in f else set()
        for u in f-{0}:
            r^=G[u.bit_length()-1]
        return r
    def lift(f):
        return apply(forms,apply(chart,f))
    R=[(lift(a),lift(b)) for a,b in P]
    A=[lift(f) for f in E]
    J=[multiply(a,b) for a,b in R]+A
    assert len(thin(n,J))==len(thin(n,H))==len(thin(n,J+H))
    log=[]
    tag,W=evaluate_pairs(n,R,A,T,limit=256,log=log)
    if negative:
        assert (tag,W)==('empty',[])
    else:
        assert tag=='verified'
        x=W[0]
        assert not values(H,x)
        w=expand(x)
        assert all(any(w[abs(v)]==int(v>0) for v in row) for row in rows)
    Random(37).shuffle(R)
    trace=[]
    got,Y=recover(n,R,A,2,trace=trace)
    assert got==tag
    if not negative:
        x=Y[0]
        assert not values(H,x)
        w=expand(x)
        assert all(any(w[abs(v)]==int(v>0) for v in row) for row in rows)
    print("signed",n,sign,len(rows),tag,W,max(a[1] for a in log),
          max(a[2] for a in log),"acquired",Y,max(a[1] for a in trace),
          max(a[2] for a in trace),flush=True)


def interleaved(t,connected):
    n=4*t
    P,E,L,R=[],[],[],[]
    for j in range(t):
        a,b,c,d=units(n)[4*j:4*j+4]
        L.append(len(P))
        P.append(({a},{b}))
        if connected:
            R.append((len(P),len(P)+1))
            P.append(({b},{c}))
        else:
            R.append(len(P))
        P.append(({c},{d}))
        E.append({a,d})
    old=(balanced(tuple(L)),balanced(tuple(R)))
    grouped=balanced(tuple(zip(L,R)))
    side=sum(3<<(2*i) for i in L)
    tests=[]
    for T,H in ((old,[]),(old,E),(grouped,E)):
        log=[]
        tag,X=evaluate_pairs(n,P,H,T,log=log)
        assert tag=='verified' and X==[0]
        tests.append((max(v[1] for v in log),max(v[2] for v in log)))
        if T==old:
            _,r,k,_=next(v for v in log if v[0]==side)
            assert (r,k)==((int(connected)+int(bool(H)))*t,
                           ((3 if H else 2) if connected else (2 if H else 1))**t)
    assert tests[-1][0]==1+int(connected)
    print("path" if connected else "disjoint",t,tests,flush=True)


if __name__=="__main__":
    for k in (2,4,6):
        for connected in (False,True):
            interleaved(k,connected)
    for t,s in [(4,0),(24,0),(2,2),(2,3),(2,10),(8,4)]:
        profile(t,s)
    for sign in (0,1):
        signed(4,0,sign)
        signed(4,0,sign,True)
        signed(2,2,sign)
