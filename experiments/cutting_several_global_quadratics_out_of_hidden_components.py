"""Isolate a constant number of quadratic tests before local guard ordering.

The input is a list of Boolean quadratics wanted zero, with no split supplied.
The tests kept outside the chart are in the original variables.
"""
from itertools import combinations
from secrets import randbits

from acquiring_an_order_before_mixed_affine_readouts import kernel
from removing_a_global_quadratic_before_local_guard_recovery import (
    acquire,add,basis,data,insert,join,layout,ordered,plane,polar,
    simple_span,solver,stars,thin,units,values)


def subsets(seq,maximum):
    for k in range(min(maximum,len(seq))+1):
        yield from combinations(seq,k)


def cuts(n,planes,lines,isolated,limit):
    """Masks on marked entries only. Coordinates start with the shared lines."""
    mark=set(isolated)
    for i,(a,b) in enumerate(planes):
        if any(x in lines for x in (a,b,a^b)):
            mark.add(i)
    if not mark:
        return
    B=[]
    piv={}
    def push(a):
        if insert(piv,a) is not None:
            B.append(a)
    for u in lines:
        push(u)
    start=len(B)
    for i,pair in enumerate(planes):
        if i not in mark:
            for u in pair:
                push(u)
    stop=len(B)
    for i in isolated:
        for u in planes[i]:
            push(u)
    added=len(B)-stop
    for u in units(n):
        push(u)
    lift=solver(B)[0]
    C=[(i,a,b,lift(a),lift(b)) for i in sorted(mark) for a,b in [planes[i]]]
    probes={}
    for j in range(start,stop):
        for t in range(1<<added):
            d=(1<<j)|(t<<stop)
            out=[0]*n
            for i,a,b,x,y in C:
                z=(((d&x).bit_count()%2)*b)^(((d&y).bit_count()%2)*a)
                while z:
                    out[z.bit_length()-1]|=1<<i
                    z^=1<<(z.bit_length()-1)
            masks=tuple(sorted(basis(out)))
            if masks:
                probes.setdefault(masks,(j,t))
    for selected in subsets(list(probes),limit):
        if selected:
            yield (tuple(sorted(basis(x for rows in selected for x in rows))),
                   tuple(probes[p] for p in selected))


def proposals(n,P,h,quick=False):
    yield (),"all",()
    # Cheap cases include independent masks on the same incidence line.
    direct=list(dict.fromkeys(m for m,_,_ in stars(n,P)))
    for part in subsets(direct,min(h,2)):
        if part:
            yield part,"stars",()
    for part in subsets(units(len(P)),min(h,2)):
        if part:
            yield part,"omit",()
    if quick:
        return
    planes=[plane(p) for p in P]
    counts={}
    for a,b in planes:
        for x in (a,b,a^b):
            counts[x]=counts.get(x,0)+1
    repeated=[x for x in counts if counts[x]>1]
    repeated.sort(key=lambda x:-counts[x])
    q=(1<<h)-1
    for lines in subsets(repeated,q):
        free=[i for i,(a,b) in enumerate(planes)
              if not any(x in lines for x in (a,b,a^b))]
        for E in subsets(free,q-len(lines)):
            for masks,ds in cuts(n,planes,lines,E,2*q):
                yield masks,"joint",(lines,E,ds)


def bounds(n,bound,h,scale):
    if bound<1 or h<1 or scale<0:
        raise ValueError("positive excess and quadratic count, nonnegative scale")
    q=(1<<h)-1
    lost=4*q*((1<<q)-1)
    M=h+lost
    B=4*q*bound+2*q+lost+M
    l=scale*n.bit_length()
    cap=3*(l+h)+M*B+2*M+(1+B*B)*(l+h+2*q+2*lost)
    return B,M,cap


def recover(n,rows,*,h=2,bound=4,scale=1,log=None):
    """Return retained span, local charts, complement and ordered global chart."""
    B,M,cap=bounds(n,bound,h,scale)
    if log is None:
        log=[]
    F,word,cols=data(n,rows)
    if solver(cols)[0](word({0})) is not None:
        log.append(("contradiction",))
        return
    S=thin(n,[polar(f) for f in F])
    P=simple_span(n,S,h,log)
    if P is None or len(S)-len(P)>h:
        return
    C=[word(polar(f)) for f in F]
    lift,rels=solver(C)
    A=[add(F,r) for r in rels]
    tried=0
    # The last pass is the completeness bound. Small passes limit the
    # number of final tests on favorable inputs, including the signed ones.
    for d,b,quick in ((bound,h,True),(bound,3*h,True),(B,M,False)):
        seen=set()
        for masks,kind,detail in proposals(n,P,h,quick):
            if masks in seen:
                continue
            seen.add(masks)
            tried+=1
            K=[add(P,z) for z in kernel(len(P),masks)] if masks else P
            if len(S)-len(K)>b:
                continue
            path=[]
            if quick and not all(map(plane,K)):
                continue
            G=simple_span(n,K,b,path)
            if G is None:
                continue
            missing=len(S)-len(G)
            if missing>b:
                continue
            H=[add(F,lift(word(p))) for p in G]
            result=join(n,H+A,G,A,d,path,losses=b-missing)
            if result is None:
                continue
            keep,charts,_=result
            W=layout(n,keep,charts)
            if W is None or len(W.tests)>cap:
                continue
            piv={}
            for f in keep:
                insert(piv,word(f))
            Q=[f for f,z in zip(F,cols) if insert(piv,z) is not None]
            restored=[word(f) for f in keep+Q]
            assert len(Q)<=b and len(basis(restored))==len(basis(cols))
            assert len(basis(restored+cols))==len(basis(cols))
            log.append(("cut",tried,kind,masks,detail,d))
            log.extend(path)
            log.append(("tests",len(W.tests),len(Q)))
            return keep,charts,Q,W
    log.append(("exhausted",tried))


def solve(n,F,*,h=2,bound=4,scale=1,draw=randbits):
    log=[]
    F=list(map(set,F))
    order=recover(n,F,h=h,bound=bound,scale=scale,log=log)
    if order is None:
        return "empty" if ("contradiction",) in log else "outside",None,log
    _,_,Q,W=order
    x=ordered(n,W,Q,draw)
    if x is None:
        return "miss",None,log
    assert not values(F,x)
    return "verified",x,log


def read(rows,**options):
    rows=tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed=acquire(rows)
    if parsed is None:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    status,x,log=solve(n,F,**options)
    if x is None:
        return status,None,log
    word=expand(x)
    assert set(word)=={abs(l) for c in rows for l in c}
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)
    return status,word,log
