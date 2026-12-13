"""Two prism names, stopping whenever inactive choices halve the activity."""
from dataclasses import replace
from fractions import Fraction as F

from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import active_graph
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from two_route_marker_odds_without_counting_prism_completions import marker_bounds


def local(w,adj,ports,depth,*,promised=False):
    """Stop before every discount. Under a promised cap omit cut degrees too."""
    if depth<0:
        raise ValueError("negative depth")
    visited = 0
    stops = set()

    def rec(v,removed,h):
        nonlocal visited
        visited += 1
        if 0<w[v]<=F(1,2):
            stops.add(v)
            return F(0),F(1,2)
        if w[v]!=1:
            raise ValueError("positive dyadic site required")
        if not h and promised:
            return F(1,32),F(1)
        children = []
        for x in adj[v]:
            if x not in removed:
                children.append(x)
                if len(children)>5:
                    raise ValueError("unpaid sixth child")
        if not h:
            return F(1,1<<len(children)),F(1)
        lo,hi = F(1),F(1)
        skip = removed|{v}
        for x in sorted(children):
            a,b = rec(x,skip,h-1)
            lo,hi = lo/(1+b),hi/(1+a)
            skip.add(x)
        return lo,hi

    x,y = ports
    a,b = rec(x,{y},depth)
    c,d = rec(y,{x},depth)
    return (1/(1+b+d),1/(1+a+c)),visited,frozenset(stops)


def estimate(rec):
    """Compatible with the earlier signed coin. The upper bound is checked."""
    b = marker_bounds(rec.triples,rec.marker)
    first = b.coin(rec)
    if first.error<F(1,4):
        return first,-1,0
    if b.kind!="00" or not all(b.activity):
        raise ValueError("expected positive 00 marker")
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    ports,_ = f.tables[f.at]
    target = 8 if min(b.activity)==1 else 9
    visits = 0
    # Use only the stopped interval on this branch.
    for h in range(target+1):
        bound,n,_ = local(w,a,ports,h)
        visits += n
        coin = replace(b,refined=bound).coin(rec)
        if coin.error<F(1,4):
            return coin,h,visits
    raise ArithmeticError("discounted envelope exceeded")


def sample(reader,pins,observations,tap,rng):
    rec = ReceivedJoin(reader,pins,observations,tap)
    return estimate(rec)[0].draw(rng)
