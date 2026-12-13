"""A single undiscounted seven on one marked endpoint. Other degrees
are at most six at unit activity, and twelve at any positive discount.
"""
from dataclasses import replace
from fractions import Fraction as F

from five_steps_between_seven_contact_prism_flags import (
    Q,S,GRID,KROOT,RotationFactors,ReceivedJoin,active_graph,marker_bounds,
    interval,terminal,least,propagate,intercept,
)

DEPTH = 16


def certificate(h=DEPTH):
    # Compare the weighted type with its own tangent BEFORE taking the max.
    assert Q==16 and S==1<<28 and KROOT==F(223,100)
    unit = terminal(5)
    half = tuple(max(S,least(lambda c:c**Q*4097**Q*2**i >=
                                 S**Q*3**i*4096**Q)) for i in range(Q+1))
    scale = tuple(least(lambda c:c**Q*2**(Q-i)>=S**Q)
                  for i in range(Q+1))

    def merge(a,b):
        return tuple(map(max,a,b))

    level = merge(unit,half)
    for step in range(1,h+1):
        a = [v**5*S for v in level]
        b = [-(-v**11*t//S**6) for v,t in zip(level,scale,strict=True)]
        if step==h:
            x = intercept([v**6 for v in level])
            return tuple((KROOT-1)**2/(KROOT**2-1-x-intercept(y)) for y in (a,b))
        level = merge(propagate(a,unit),propagate(b,half))


def eligible(w,adj,ports):
    for v,row in adj.items():
        if not row:
            continue
        if w[v]==1:
            if len(row)>6 and (v!=ports[0] or len(row)>7):
                return False
        elif w[v]>F(1,2) or len(row)>12:
            return False
    return True


def estimate(rec):
    first = marker_bounds(rec.triples,rec.marker)
    coin = first.coin(rec)
    if coin.error<F(1,4):
        return coin,-1,0
    if first.kind!="00" or not all(first.activity):
        raise ValueError("positive both-absent edge required")
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    ports,_ = f.tables[f.at]
    x,y = sorted(ports,key=lambda v:(w[v]==1,len(a[v])),reverse=True)
    if w[x]!=1 or not eligible(w,a,(x,y)):
        raise ValueError("outside the marked seven or discounted cap")
    calls = 0
    lo,hi = first.refined
    for j in range(DEPTH+1):
        (l,u),used = interval(w,a,(x,y),j,max_children=11)
        calls += used
        lo,hi = max(lo,l),min(hi,u)
        if hi<lo:
            raise ArithmeticError("inconsistent intervals")
        coin = replace(first,refined=(lo,hi)).coin(rec)
        if coin.error<F(1,4):
            return coin,j,calls
    raise ArithmeticError("failed guaranteed width")


def sample(reader,pins,observations,tap,rng):
    return estimate(ReceivedJoin(reader,pins,observations,tap))[0].draw(rng)


if __name__=="__main__":
    a,b = certificate()
    calls = 2*(11**(DEPTH+1)-1)//10
    price = max(a,b)+F(24*calls,GRID)
    print("other unit",a,float(a),"other discounted",b,float(b))
    print("last visit bound",calls,"width",float(price))
    assert price<F(4995,10000)
    assert price/2+F(1,1<<23)<F(1,4)
