"""Signed quarter draw after coalescing two independent unit twins.

All contacts of a unit visit come last. Price their joint vacancy after
deleting z, then reinsert z by one fractional-linear update.
"""
from dataclasses import replace
from fractions import Fraction as F

from bounding_contacts_repeated_below_independent_prism_twins import GRID,H
from quarter_sampling_with_two_twin_prism_exceptions import (
    ReceivedJoin,RotationFactors,active_graph,marker_bounds,coalesce,estimate as previous,
)


def interval(w,a,ports,z,depth,*,trace=None):
    x,y = ports
    contacts = {u for u in a[z] if w[u]==1}
    S = GRID
    visits = 0

    def children(order,removed,h):
        low = high = S
        for j in order:
            l,u = rec(j,removed,h)
            low = low*S//(S+u)
            high = -(-high*S//(S+l))
            removed.add(j)
        return low,high

    def rec(v,skip,h):
        nonlocal visits
        visits += 1
        if w[v]<=F(1,2):
            return 0,S//2
        kids = a[v]-skip
        assert v!=z and z not in kids and len(kids)<=5 and w[v]==1
        if h==0:
            return S//32,S
        group = kids&contacts if z not in skip else set()
        removed = skip|{v}
        lo,hi = children(sorted(kids-group),removed,h-1)
        if not group:
            return lo,hi
        # The next product A uses the graph without the hub. The last
        # child call leaves every contact in this group deleted.
        removed.add(z)
        l,u = children(sorted(group),removed,h-1)
        four = three = 0
        for j in contacts:
            if j in removed:
                continue
            if len(a[j]-removed)<=3:
                three += 1
            else:
                four += 1
            if three+four==10:
                break
        b = 3*16**four*8**three
        c = 17**four*9**three
        if trace is not None:
            trace[len(group),four,three] += 1
        # Round the whole product outward only once after the tilt.
        return lo*l//S,-(-hi*u*(b+c)//(c*S+b*u))

    l,u = rec(x,{y},depth)
    p,q = rec(y,{x},depth)
    return (F(S,S+u+q),F(S,S+l+p)),visits


def estimate(rec):
    try:
        return previous(rec)
    except ValueError as e:
        if str(e)!="unresolved independent twins":
            raise
    base = marker_bounds(rec.triples,rec.marker)
    f = RotationFactors(rec.triples,rec.marker)
    ports,_ = f.tables[f.at]
    w,a,z,mult = coalesce(*active_graph(f),ports)
    assert mult==3 and base.kind=="00" and all(base.activity)
    low,high = base.refined
    calls = 0
    for h in range(1,H+2):
        (l,u),n = interval(w,a,ports,z,h)
        calls += n
        low,high = max(l,low),min(u,high)
        assert low<=high
        coin = replace(base,refined=(low,high)).coin(rec)
        if coin.error<F(1,4):
            return coin,h,calls
    raise ArithmeticError("outside the independent twin bound")


def sample(reader,pins,obs,tap,rng):
    return estimate(ReceivedJoin(reader,pins,obs,tap))[0].draw(rng)
