"""A single extra unit z off the observed edge.

Discounted vertices are cut immediately. If z is present, visit it first,
or give its neighbors priority. In the latter case every subsequent child
can use the smaller degree bound for z. All directed comparisons are exact.
"""
from dataclasses import replace
from fractions import Fraction as F

from five_steps_between_seven_contact_prism_flags import (
    Q,S,GRID,active_graph,terminal,propagate,least,intercept,ReceivedJoin,
    RotationFactors,marker_bounds,
)

DEPTH = 16


def widths(h=DEPTH):
    assert Q==16 and S==1<<28
    stopped = tuple(least(lambda v:v**Q*2**i>=S**Q*3**i) for i in range(Q+1))
    def union(a,b):
        return tuple(map(max,a,b))

    def products(*args):
        from math import prod
        k = len(args)
        return tuple(-(-(prod(v)*S**6)//S**k) for v in zip(*args,strict=True))

    # r: no exceptional children in the whole subtree
    # u,v: the exceptional unit itself, with six or seven remaining children
    # c: regular root with z of residual degree <=7 somewhere below
    # a,b: regular root next to, or away from, z of residual degree <=8
    r = c = a = b = union(terminal(5),stopped)
    u,v = terminal(6),terminal(7)
    for i in range(1,h+1):
        reg = products(*([r]*5))
        high = products(*([r]*6))
        very = products(*([r]*7))
        near7 = products(u,r,r,r,r)
        off7 = products(c,c,c,c,c)
        near8 = products(v,r,r,r,r)
        off8 = union(products(b,b,b,b,b),products(a,c,c,c,c))
        if i==h:
            break
        def ordinary(row):
            return union(stopped,propagate(row,terminal(5)))
        r = ordinary(reg)
        u,v = propagate(high,terminal(6)),propagate(very,terminal(7))
        c = ordinary(union(near7,off7))
        a,b = ordinary(near8),ordinary(off8)

    def width(k,left,right=None):
        k = F(k,100)
        x = intercept(left,root=k)
        y = intercept(right,root=k) if right is not None else F(1,2)
        assert k*k>1+x+y
        return (k-1)**2/(k*k-1-x-y)

    return (width(224,near7,near7),width(224,near8,off7),
            width(222,off8,off8),width(213,off7),width(213,reg))


def local(w,a,ports,z,h):
    calls = 0
    def rec(v,skip,depth):
        nonlocal calls
        calls += 1
        if w[v]<=F(1,2):
            return 0,GRID//2
        row = a[v]-skip
        if len(row)>(7 if v==z else 5):
            raise ValueError("degree promise violated")
        if not depth:
            return GRID>>len(row),GRID
        removed = skip|{v}
        def key(j):
            return (j!=z,z not in a[j],j)
        low = high = GRID
        for j in sorted(row,key=key):
            x,y = rec(j,removed,depth-1)
            low,high = low*GRID//(GRID+y),-(-high*GRID//(GRID+x))
            removed.add(j)
        return low,high
    x,y = ports
    l,u = rec(x,{y},h)
    p,q = rec(y,{x},h)
    return (F(GRID,GRID+u+q),F(GRID,GRID+l+p)),calls


def eligible(w,a,ports):
    roots = sorted(ports,key=lambda v:w[v],reverse=True)
    x,y = roots
    extra = [v for v in a if w[v]==1 and len(a[v])>6]
    if not extra:
        return None
    if len(extra)>1 or extra[0] in roots:
        raise ValueError("expected one unmarked exception")
    z, = extra
    if w[y]==1:
        if len(a[z])<=8:
            return z
    elif len(a[z])==7 and (z not in a[x] or z in a[y]):
        return z
    raise ValueError("outside certified placement")


def estimate(rec):
    first = marker_bounds(rec.triples,rec.marker)
    coin = first.coin(rec)
    if coin.error<F(1,4):
        return coin,-1,0
    if first.kind!="00" or not all(first.activity):
        raise ValueError("expected a positive both-absent edge")
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    ports,_ = f.tables[f.at]
    z = eligible(w,a,ports)
    lo,hi = first.refined
    calls = 0
    for h in range(DEPTH+1):
        (l,u),visits = local(w,a,ports,z,h)
        calls += visits
        lo,hi = max(l,lo),min(u,hi)
        if hi<lo:
            raise ArithmeticError("incompatible enclosures")
        coin = replace(first,refined=(lo,hi)).coin(rec)
        if coin.error<F(1,4):
            return coin,h,calls
    raise ArithmeticError("exceeded certified width")


def sample(reader,pins,observations,tap,rng):
    return estimate(ReceivedJoin(reader,pins,observations,tap))[0].draw(rng)


if __name__=="__main__":
    result = widths()
    print("both-near,one-near,neither,mixed-far,mixed-common",result)
    print(tuple(map(float,result)))
    visits = 2*(7**(DEPTH+1)-1)//6
    cap = max(result)+F(14*visits,GRID)
    print("last visits",visits,"width",float(cap))
    assert cap<F(49995,10**5) and cap/2+F(1,1<<23)<F(1,4)
