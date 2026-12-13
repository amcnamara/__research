"""Weighted conflict graph acquired from one received two-route prism.

Use actual positive neighbors after equality and suppression. The independent
set marginal is only needed when the marked choice is the third rotation.
"""

from dataclasses import replace
from fractions import Fraction as F

from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from two_route_marker_odds_without_counting_prism_completions import marker_bounds


D = 8192
WIDTH = F(183936,369083)


def attenuate(lo,hi,activity):
    """Floor and ceil only after computing the entire child product."""
    p,q = activity.numerator,activity.denominator
    if not 0<=p<=q:
        raise ValueError("expected a nonnegative activity at most one")
    return lo*p//q,(hi*p+q-1)//q


def active_graph(factors):
    w = {v:F(b,a) for v,(a,b) in factors.weights.items()}
    neighbors = {v:set() for v in w}
    for v,u in factors.edges:
        if w[v] and w[u]:
            neighbors[v].add(u)
            neighbors[u].add(v)
    return w,neighbors


def odds(w,neighbors,v,excluded,depth):
    if not w[v]:
        return 0,0
    kids = neighbors[v]-excluded
    if len(kids)>5:
        raise ValueError("more than five other positive neighbors in the unfolding")
    if not depth:
        return attenuate(D//32,D,w[v])
    removed = excluded|{v}
    a = b = D
    for u in sorted(kids):
        lo,hi = odds(w,neighbors,u,removed,depth-1)
        a,b = a*D//(D+hi),(b*D+D+lo-1)//(D+lo)
        removed.add(u)
    return attenuate(a,b,w[v])


def both_absent(w,neighbors,ports,depth=8):
    u,v = ports
    if v not in neighbors[u] or u not in neighbors[v]:
        raise ValueError("expected two positive adjacent ports")
    a,b = odds(w,neighbors,u,{v},depth)
    c,d = odds(w,neighbors,v,{u},depth)
    return F(D,D+b+d),F(D,D+a+c)


def weighted_bounds(triples,marker):
    """Keep all previously certified modes, including zeros and inactive splits."""
    old = marker_bounds(triples,marker)
    if old.kind!="00" or not all(old.activity):
        return old
    f = RotationFactors(triples,marker)
    w,neighbors = active_graph(f)
    ports,_ = f.tables[f.at]
    lo,hi = both_absent(w,neighbors,ports)
    if hi-lo>WIDTH:
        raise ArithmeticError("outside the continuous enclosure")
    a,b = old.refined
    if min(hi,b)<max(lo,a):
        raise ArithmeticError("inconsistent certified intervals")
    return replace(old,refined=(max(a,lo),min(b,hi)))


def estimate_received(model):
    bounds = weighted_bounds(model.triples,model.marker)
    coin = bounds.coin(model)
    if coin.error>=F(1,4):
        raise ValueError("uncertified observation")
    return bounds,coin


def estimate_numbered(reader,pins,observations,tap):
    """Pass a numbered clause reader. No flags or inverted bit are arguments."""
    return estimate_received(ReceivedJoin(reader,pins,observations,tap))


def sample_numbered(clauses,pins,observations,tap,rng):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    return estimate_numbered(PackedReader(clauses),pins,observations,tap)[1].draw(rng)
