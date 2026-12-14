"""One unknown quadratic on a sum of hidden ordered polar components."""
from secrets import randbits

from acquiring_an_order_before_mixed_affine_readouts import (
    acquire,add,basis,insert,plane,polar,solver,thin,units,values)
from combining_supplied_guard_orders_without_interleaving import layout
from keeping_quadratic_tests_out_of_the_recovered_guard_order import (
    data,divide,ordered,recover as bounded,simple_span)
from recovering_independent_polar_components_from_mixed_rows import (
    best,join_relations,local_rows,split)


def stars(n,P):
    """One basis coordinate can be wrong on many rows with a common normal."""
    planes=[plane(p) for p in P]
    groups={}
    for i,(a,b) in enumerate(planes):
        for L in (a,b,a^b):
            groups.setdefault(L,[]).append(i)
    for L,indices in groups.items():
        if len(indices)<2:
            continue
        # A basis chosen first from L and the nonincident planes. Complete
        # freely. This does not require locating the correct anchor.
        piv={}
        B=[]
        def use(a):
            if insert(piv,a) is not None:
                B.append(a)
        use(L)
        for j,pair in enumerate(planes):
            if j not in indices:
                for a in pair:
                    use(a)
        for a in units(n):
            use(a)
        lift=solver(B)[0]
        coefficients=[(i,lift(next(q for q in planes[i] if q!=L)))
                      for i in indices]
        for j in range(1,n):
            mask=sum(1<<i for i,x in coefficients if x>>j&1)
            if mask:
                yield mask,L,j


def candidates(n,P,missing):
    yield 0,"span",None
    if missing:
        return
    yield from ((1<<i,"omit",i) for i in range(len(P)))
    seen=set(units(len(P)))
    for m,L,j in stars(n,P):
        if m not in seen:
            seen.add(m)
            yield m,"star",(L,j)


def affine(F,word):
    return [add(F,z) for z in solver([word(polar(f)) for f in F])[1]]


def local_order(n,R,bound,left,losses=2):
    # A polar without a local lift removes one equation but might leave
    # every support normal. Include missing positions even at zero extras.
    W=best(n,R,bound+losses)
    if W is not None:
        return R,W,[]
    for h in range(1,left+1):
        out=bounded(n,R,extras=h,max_jumps=bound+losses)
        if out is not None:
            return out


def excess(n,P,parts):
    # Count all polar dimensions, even those without a local affine tail.
    inside=[solver(U)[0] for U in parts]
    sizes=list(map(len,parts))
    for p in P:
        a,b=plane(p)
        i=next(i for i,test in enumerate(inside) if test(a) is not None)
        assert inside[i](b) is not None
        sizes[i]-=1
    return sizes


def join(n,F,P,A,bound,log,losses=2):
    # P is a simple basis of the attempted polar space.
    parts=split(n,P)
    if parts is None:
        return
    sizes=excess(n,P,parts)
    blocks=join_relations(parts,basis(sum(f) for f in A),
                          [max(1,d) for d in sizes],bound,log)
    if blocks is None:
        return
    keep=A.copy()
    charts=[]
    moved=[]
    for U in blocks:
        R=local_rows(n,F,U)
        result=local_order(n,R,bound,losses-len(moved),losses)
        if result is None:
            return
        H,W,X=result
        moved.extend(X)
        keep.extend(H)
        # Some unused normals may have disappeared along with X. Keep
        # their slots free in the global chart for the final tests.
        _,word,_=data(n,H)
        V=basis([sum(f) for f in affine(H,word)]+[
            sum(t^e for t in polar(f) if t&e) for f in H for e in units(n)])
        if V:
            charts.append((V,W))
        log.append(("local",len(U),len(V),len(W.tests),len(X)))
    # An exceptional row can lack a lift supported only on its own block.
    kept,word,cols=data(n,keep)
    piv={}
    for c in cols:
        insert(piv,c)
    extra=[f for f in F if insert(piv,word(f)) is not None]
    if len(extra)<=losses:
        return kept,charts,extra


def recover(n,rows,*,bound=4,scale=1,log=None):
    """Return (kept rows, local charts, extra list, full chart) if acquired."""
    if bound<1 or scale<0:
        raise ValueError("positive group excess and nonnegative scale required")
    if log is None:
        log=[]
    F,word,cols=data(n,rows)
    if solver(cols)[0](word({0})) is not None:
        log.append(("contradiction",))
        return
    S=thin(n,[polar(f) for f in F])
    P=simple_span(n,S,1,log)
    if P is None or len(P)+1<len(S):
        return
    C=[word(polar(f)) for f in F]
    lift,rels=solver(C)
    A=[add(F,r) for r in rels]
    R=[add(F,lift(word(p))) for p in P]
    piv={}
    for p in P:
        insert(piv,word(p))
    rest=[f for f,c in zip(F,C) if insert(piv,c) is not None]
    cap=2*bound+2
    count=scale*n.bit_length()
    limit=3*(count+1)+2*cap+4+(1+cap*cap)*(count+2)
    tried=0
    for d in dict.fromkeys((bound,cap)):
        for mask,kind,entry in candidates(n,P,rest):
            tried+=1
            if mask:
                B,_=divide(P,mask)
                H,q=divide(R,mask)
                extra=[q]
            else:
                B,H,extra=P,R,rest
            path=[]
            result=join(n,H+A,B,A,d,path)
            if result is None:
                continue
            keep,charts,X=result
            W=layout(n,keep,charts)
            if W is None or len(W.tests)>limit:
                continue
            Q=extra+X
            a=[word(f) for f in keep+Q]
            assert len(Q)<=3 and len(basis(a))==len(basis(cols))==len(basis(a+cols))
            log.append(("cut",tried,kind,entry,mask,d))
            log.extend(path)
            log.append(("tests",len(W.tests),len(Q)))
            return keep,charts,Q,W
    log.append(("exhausted",tried))


def solve(n,F,*,bound=4,scale=1,draw=randbits):
    log=[]
    F=list(map(set,F))
    order=recover(n,F,bound=bound,scale=scale,log=log)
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
