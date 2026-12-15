"""A positive single tour. Rotate the starting wire and change one chord.

All impulse columns for a fixed start travel through the same prefix updates.
A failed sweep alone gives no negative certificate.
"""

import finding_a_cover_by_one_ternary_equation_per_square as f
from choosing_a_signed_arc_with_one_condition_on_six_terminals import read as acquire


def visits(P,g,side=0):
    mate=({}, {})
    for i,p in enumerate(P):
        for j,(e,h) in enumerate((p[:2],p[2:])):
            mate[j][e]=i,h
            mate[j][h]=i,e
    out=[]
    wire=g
    for _ in range(2*len(P)):
        i,w=mate[side][wire]
        out.append((wire,i,w))
        side^=1
        wire=w
        if wire==g:
            return out if len(out)==2*len(P) else None
    raise ValueError("invalid pairing")


def response(order):
    n=len(order)//2
    opened={}
    columns={}
    y=(0,0)
    good=0
    for j,(_,i,e) in enumerate(order):
        if i not in opened:
            # At a first visit y'=-y+z_i, so the increment is y+z_i mod 3.
            change=f.plus(y,f.L(i))
            opened[i]=change
        else:
            # At the second visit y'=y-change. Check only the i-th column.
            d=opened[i]
            a,b=f.plus(y,d)
            if not ((a|b)>>i)&1:
                good|=1<<i
            change=d[::-1]
        y=f.plus(y,change)
        columns[e]=y[::-1] if j%2 else y
    assert not any(y) and len(opened)==n and len(columns)==2*n
    return good,columns


def rotations(P,g):
    T=visits(P,g)
    if not T:
        return
    for side,T in enumerate((T,[(b,j,a) for a,j,b in reversed(T)])):
        for t in range(len(T)):
            order=T[t:]+T[:t]
            good,X=response(order)
            yield side,t,order,good,X


def sweep(P,e,g,v,log=None,limit=None):
    if e==g:
        return False if v else {j:0 for p in P for j in p}
    if not v:
        return {j:0 for p in P for j in p}
    for side,t,order,good,X in rotations(P,g):
        a,b=f.plus(X[e],X[g][::-1])
        ok=good&(a|b)
        if not ok:
            continue
        i=(ok&-ok).bit_length()-1
        # Nonzero scalars are their own inverses in the ternary field.
        h=f.L(i,v*(1 if (a>>i)&1 else -1))
        Y={j:f.value(h,f.plus(r,X[g][::-1])) for j,r in X.items()}
        assert Y[g]==0 and Y[e]==v
        assert all((Y[x]+Y[y]-Y[z]-Y[w])%3==0 and
                   (Y[x]==Y[y] or Y[z]==Y[w]) for x,y,z,w in P)
        if log is not None:
            log.append((len(P),e,g,side,t,order[0][0],i,good.bit_count(),ok.bit_count()))
        return Y
    return None


def read(C,literal,log=None):
    return acquire(C,literal,log,backend=sweep)
