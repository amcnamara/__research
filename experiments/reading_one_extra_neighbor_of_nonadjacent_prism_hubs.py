"""Quarter draw after one unequal incidence on nonadjacent remote units."""
from dataclasses import replace
from fractions import Fraction as F

from charging_a_private_contact_beside_common_prism_neighbors import (
    DEPTH, GRID, MANY, FRESH, SPENT,
)
from conditioning_on_the_whole_contact_group_at_independent_prism_twins import (
    H, ReceivedJoin, RotationFactors, active_graph, marker_bounds, coalesce,
    interval as shared_interval, estimate as previous,
)


def identify(w,a,ports):
    if len(ports)!=2 or any(w[j]!=1 or len(a[j])>6 for j in ports):
        raise ValueError("need ordinary unit endpoints")
    hubs = [v for v in a if w[v]==1 and len(a[v])>6]
    if len(hubs)!=2:
        raise ValueError("need two exceptional units")
    z,t = sorted(hubs,key=lambda v:-len(a[v]))
    if (t in a[z] or a[z]&set(ports) or not a[t]<a[z] or
            len(a[z])!=len(a[t])+1):
        raise ValueError("need nonadjacent remote units with one private contact")
    p, = a[z]-a[t]
    return z,t,p


def interval(w,a,ports,hubs,depth,*,trace=None):
    z,t,p = hubs
    if w[p]<=F(1,2):
        # The discounted p is a stop. Erasing its edge just for computing
        # the upper price three leaves every ordinary product bound valid.
        adj = dict(a)
        adj[p],adj[z] = a[p]-{z},a[z]-{p}
        weights,merged,v,m = coalesce(w,adj,ports)
        assert m==3
        return shared_interval(weights,merged,ports,v,depth)
    common = {v for v in a[t] if w[v]==1}
    S = GRID
    visits = 0

    def children(order,removed,h):
        lo = hi = S
        for j in order:
            l,u = rec(j,removed,h)
            lo = lo*S//(S+u)
            hi = -(-hi*S//(S+l))
            removed.add(j)
        return lo,hi

    def rec(v,skip,h):
        nonlocal visits
        visits += 1
        if w[v]<=F(1,2):
            return 0,S//2
        kids = a[v]-skip
        assert v not in hubs[:2] and z not in kids and t not in kids
        assert len(kids)<=5 and w[v]==1
        if not h:
            return S//32,S
        shared = kids&common if t not in skip else set()
        extra = p in kids and z not in skip
        other = kids-shared
        if extra:
            other.remove(p)
        removed = skip|{v}
        lo,hi = children(sorted(other),removed,h-1)
        if not shared and not extra:
            return lo,hi
        if trace is not None:
            trace[z in skip,extra,len(shared)] += 1
        # Y uses the graph with t retained. Conditional on p absent,
        # the remaining joint vacancy B is measured with both hubs out.
        removed.add(z)
        if extra:
            yl,yu = children((p,),removed,h-1)
        removed.add(t)
        bl,bu = children(sorted(shared),removed,h-1)
        B = F(bu,S)
        if z in skip:
            # Only t was present to begin with. Charge at most one.
            factor = 2*B/(1+B)
            lower = lo*bl//S
        else:
            q = F(1)
            count = 0
            for j in common:
                if j not in removed:
                    q *= SPENT if len(a[j]-removed)<=3 else FRESH
                    count += 1
                    if count==MANY:
                        break
            if extra:
                Y = F(yu,S)
                factor = Y*B*(1+3*q)/(1+B*q+2*B*q*Y)
                lower = lo*bl*yl//(S*S)
            else:
                assert p not in removed
                k = len(a[p]-removed)
                assert k<=5
                r = q*(1+2/(1+F(1,1<<k)))
                factor = B*(1+r)/(1+B*r)
                lower = lo*bl//S
        return lower,-(-hi*factor.numerator//factor.denominator)

    x,y = ports
    l,u = rec(x,{y},depth)
    b,c = rec(y,{x},depth)
    return (F(S,S+u+c),F(S,S+l+b)),visits


def estimate(rec):
    base = marker_bounds(rec.triples,rec.marker)
    coin = base.coin(rec)
    if coin.error<F(1,4):
        return coin,-1,0
    if base.kind!="00" or not all(base.activity):
        raise ValueError("expected both-absent marker")
    f = RotationFactors(rec.triples,rec.marker)
    ports,_ = f.tables[f.at]
    w,a = active_graph(f)
    high = [v for v in a if w[v]==1 and len(a[v])>6]
    if len(high)<2 or (len(high)==2 and a[high[0]]==a[high[1]]):
        return previous(rec)
    hubs = identify(w,a,ports)
    limit = DEPTH if w[hubs[2]]==1 else H
    low,upper = base.refined
    calls = 0
    for h in range(1,limit+2):
        (l,u),n = interval(w,a,ports,hubs,h)
        calls += n
        low,upper = max(low,l),min(upper,u)
        assert low<=upper
        coin = replace(base,refined=(low,upper)).coin(rec)
        if coin.error<F(1,4):
            return coin,h,calls
    raise ArithmeticError("outside one-private-contact bound")


def sample(reader,pins,obs,tap,rng):
    return estimate(ReceivedJoin(reader,pins,obs,tap))[0].draw(rng)
