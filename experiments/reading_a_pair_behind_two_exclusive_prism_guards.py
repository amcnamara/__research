"""Read a signed both-absent tap with two mutually exclusive guards."""
from dataclasses import replace
from fractions import Fraction as F

from exclusive_prism_hubs_covering_opposite_marker_arms import HEIGHT,GRID,charged
from conditioning_on_the_whole_contact_group_at_independent_prism_twins import (
    ReceivedJoin,RotationFactors,active_graph,marker_bounds,estimate as twins,
)


def orient(w,a,ports):
    if len(ports)!=2 or any(w[v]!=1 or len(a[v])>6 for v in ports):
        raise ValueError("two ordinary unit marks required")
    hubs = [v for v in a if w[v]==1 and len(a[v])>6]
    if len(hubs)!=2:
        raise ValueError("two exceptional units required")
    z,u = hubs
    marks = set(ports)
    if u not in a[z] or marks&(a[z]|a[u]):
        raise ValueError("the guards must be adjacent and remote")
    for order in ((z,u),(u,z)):
        if all(all(w[j]==1 and j in a[v] for j in a[i]-marks)
               for i,v in zip(ports,order)):
            return order
    raise ValueError("no opposite cover of the two arms")


def side(w,a,x,y,z,u,h):
    """Return vacancy of all outside x contacts given z absent, roots deleted."""
    S = GRID
    touches = {v for v in a[u] if w[v]==1 and v!=z}
    visits = 0

    def children(kids,removed,depth):
        l = r = S
        for j in sorted(kids):
            b,c = rec(j,removed,depth)
            l,r = l*S//(S+c),-(-r*S//(S+b))
            removed.add(j)
        return l,r

    def visit(kids,removed,depth):
        direct = kids&touches if u not in removed else set()
        lo,hi = children(kids-direct,removed,depth)
        if not direct:
            return lo,hi
        removed.add(u)
        l,r = children(direct,removed,depth)
        m = 0
        for j in touches:
            if j not in removed and len(a[j]-removed)<=4:
                m += 1
                if m==10:
                    break
        p,q = 16**m,17**m
        return lo*l//S,-(-hi*r*(p+q)//(q*S+p*r))

    def rec(v,skip,depth):
        nonlocal visits
        visits += 1
        if w[v]<=F(1,2):
            return 0,S//2
        kids = a[v]-skip
        assert v not in (z,u) and u not in kids and w[v]==1 and len(kids)<=5
        if not depth:
            return S//32,S
        return visit(kids,skip|{v},depth-1)

    marks = {x,y}
    lo,hi = visit(a[x]-marks,marks|{z},h)
    return F(lo,S),F(hi,S),visits


def interval(w,a,ports,guards,h):
    x,y = ports
    z,u = guards
    l,r,i = side(w,a,x,y,z,u,h)
    s,t,j = side(w,a,y,x,u,z,h)
    bound = min(charged(r)+charged(t),2*r/(1+r)+2*t/(1+t))
    assert l+s<=bound
    return (1/(1+bound),1/(1+l+s)),i+j


def estimate(rec):
    base = marker_bounds(rec.triples,rec.marker)
    early = base.coin(rec)
    if early.error<F(1,4):
        return early,-1,0
    if base.kind!="00" or not all(base.activity):
        raise ValueError("expected a positive both-absent marker")
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    ports,_ = f.tables[f.at]
    hubs = [v for v in a if w[v]==1 and len(a[v])>6]
    if len(hubs)<2 or (len(hubs)==2 and
                      a[hubs[0]]-{hubs[1]}==a[hubs[1]]-{hubs[0]}):
        return twins(rec)
    order = orient(w,a,ports)
    low,high = base.refined
    calls = 0
    for h in range(HEIGHT+1):
        (l,r),m = interval(w,a,ports,order,h)
        low,high = max(l,low),min(r,high)
        calls += m
        assert low<=high
        coin = replace(base,refined=(low,high)).coin(rec)
        if coin.error<F(1,4):
            return coin,h,calls
    raise ArithmeticError("outside the certified arm range")


def sample(reader,pins,obs,tap,rng):
    return estimate(ReceivedJoin(reader,pins,obs,tap))[0].draw(rng)
