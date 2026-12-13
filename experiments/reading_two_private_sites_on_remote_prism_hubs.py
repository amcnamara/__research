"""Joint vacancy on two nonadjacent hubs, each with a private neighbor.

Always check the final signed radius. An inconclusive interval is a
refusal. The uniform promises proved in the note are sufficient.
"""
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations

from reading_one_extra_neighbor_of_nonadjacent_prism_hubs import (
    ReceivedJoin, RotationFactors, active_graph, marker_bounds, estimate as prior,
    interval as single, shared_interval, DEPTH as ONE_DEPTH, H as TWIN_DEPTH,
)

DEPTH = 28
S = 1<<112


def identify(w,a,ports):
    if len(ports)!=2 or any(w[j]!=1 or len(a[j])>6 for j in ports):
        raise ValueError("expected ordinary units at an edge")
    hubs = sorted(j for j in a if w[j]==1 and len(a[j])>6)
    if len(hubs)!=2:
        raise ValueError("expected two high units")
    z,t = hubs
    if (t in a[z] or (a[z]|a[t])&set(ports) or len(a[z]-a[t])!=1 or len(a[t]-a[z])!=1):
        raise ValueError("need nonadjacent remote units, one private neighbor each")
    p, = a[z]-a[t]
    q, = a[t]-a[z]
    return z,t,p,q


def joint(w,a,ports,hubs,depth,*,trace=None):
    z,t,p,q = hubs
    if w[p]!=1 or w[q]!=1:
        # Discounted children always stop. The remaining hub's group
        # still pays at most one; common-only groups pay the old upper.
        if w[q]==1:
            z,t,p,q = t,z,q,p
        adj = dict(a)
        adj[q],adj[t] = a[q]-{t},a[t]-{q}
        if w[p]!=1:
            # The reduced degrees may be six. Merge the two original
            # exceptions directly without rediscovering them by degree.
            merged = {i:s-{t} for i,s in adj.items() if i!=t}
            merged[p],merged[z] = merged[p]-{z},merged[z]-{p}
            return shared_interval(w,merged,ports,z,depth)
        return single(w,adj,ports,(z,t,p),depth)
    common = {i for i in a[z]&a[t] if w[i]==1}
    owner = {p:z,q:t}
    visits = 0

    def children(order,deleted,h):
        low = high = S
        for j in order:
            l,u = rec(j,deleted,h)
            low = low*S//(S+u)
            high = -(-high*S//(S+l))
            deleted.add(j)
        return low,high

    def charge(deleted):
        # Ten distinct names suffice for the long list. No product of
        # independent probabilities is taken, even for the two privates.
        r = F(1)
        seen = 0
        for v in sorted(common-deleted):
            d = len(a[v]-deleted)
            r *= F(16,17) if d>3 else (F(8,9) if d==3 else F(4,5))
            seen += 1
            if seen==10:
                break
        return r

    def private(j,deleted,h):
        # Restore its owner only AFTER pricing this vacancy. The other
        # hub remains in the recursive call, with its real neighborhood.
        return children((j,),deleted|{owner[j]},h)

    def mixed(y,b,r):
        return y*b*(1+3*r)/(1+r*b+2*r*b*y)

    def block(order,D,deleted,h):
        # Keep both hubs out of the deletion list until computing
        # the vacancy of each private. In any child call remove its owner.
        lo = hi = F(1)
        if len(order)==2:
            j,second = order
            l,u = private(j,deleted,h)
            r = charge(deleted|{z,t})
            lo,hi = F(l,S),mixed(F(u,S),1,r)
            deleted.add(j)
            order = (second,)
        if order:
            j, = order
            l,u = private(j,deleted,h)
            deleted.add(j)
        deleted.update((z,t))
        b,c = children(sorted(D),deleted,h)
        B = F(c,S)
        r = charge(deleted)
        if order:
            return lo*F(l*b,S*S),hi*mixed(F(u,S),B,r)
        # Here both privates survive. The simultaneous term uses a
        # conditional vacancy bound for the second named site.
        def cap(v):
            assert v not in deleted
            d = len(a[v]-deleted)
            return F(1,1+F(1,1<<d))
        weight = r*((1+cap(p))*(1+cap(q))-1)
        return F(b,S),B*(1+weight)/(1+B*weight)

    def rec(v,skip,h):
        nonlocal visits
        visits += 1
        if w[v]<=F(1,2):
            return 0,S//2
        kids = a[v]-skip
        live = {z,t}-skip
        assert v not in (z,t) and not kids&live and w[v]==1 and len(kids)<=5
        if not h:
            return S//32,S
        deleted = skip|{v}
        if not live:
            return children(sorted(kids),deleted,h-1)
        if len(live)==1:
            j, = live
            D = {i for i in kids&a[j] if w[i]==1}
            low,high = children(sorted(kids-D),deleted,h-1)
            if not D:
                return low,high
            deleted.add(j)
            b,c = children(sorted(D),deleted,h-1)
            return low*b//S,-(-high*2*c//(S+c))
        D = kids&common
        extras = kids&{p,q}
        low,high = children(sorted(kids-D-extras),deleted,h-1)
        if not D and not extras:
            return low,high
        if trace is not None:
            trace[len(D),len(extras)] += 1
        rows = [block(order,D,deleted.copy(),h-1) for order in permutations(sorted(extras))]
        l,u = max(x for x,_ in rows),min(y for _,y in rows)
        assert 0<=l<=u<=1
        return low*l.numerator//l.denominator,-(-high*u.numerator//u.denominator)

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
        raise ValueError("expected two active arms and the vacancy marker")
    f = RotationFactors(rec.triples,rec.marker)
    ports,_ = f.tables[f.at]
    w,a = active_graph(f)
    try:
        hubs = identify(w,a,ports)
    except ValueError:
        return prior(rec)
    limit = ONE_DEPTH if any(w[v]!=1 for v in hubs[2:]) else DEPTH
    if all(w[v]!=1 for v in hubs[2:]):
        limit = TWIN_DEPTH
    low,high = base.refined
    calls = 0
    for h in range(1,limit+2):
        (l,u),n = joint(w,a,ports,hubs,h)
        low,high = max(low,l),min(high,u)
        calls += n
        assert low<=high
        coin = replace(base,refined=(low,high)).coin(rec)
        if coin.error<F(1,4):
            return coin,h,calls
    raise ValueError("opposite-private price inconclusive")


def sample(reader,pins,obs,tap,rng):
    return estimate(ReceivedJoin(reader,pins,obs,tap))[0].draw(rng)
