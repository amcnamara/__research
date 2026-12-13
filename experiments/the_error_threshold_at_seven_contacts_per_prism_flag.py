"""Two original prism names at the limiting error for seven contacts.

The upper rule is finite and uses no estimate of the independent-set count.
The reduction below the threshold uses separate, explicitly priced queries.
"""

from dataclasses import dataclass, replace
from fractions import Fraction as F
from math import ceil

import networkx as nx

from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from two_route_marker_odds_without_counting_prism_completions import MarkerBounds
from unit_degree_seven_at_a_both_absent_prism_rotation import checked, estimate


def directed(x, steps, bits, *, upper):
    """One directed bound on iterated (1+x)^-6. Change rounding side each step."""
    scale = 1 << bits
    up = upper ^ (steps % 2 == 1)
    y = ceil(scale*x) if up else int(scale*x)
    top = scale**7
    for _ in range(steps):
        up = not up
        denominator = (scale+y)**6
        y = ((top+denominator-1) if up else top)//denominator
    return F(y,scale)


def symmetric(x):
    return 1/(1+2*x)


def precision(m=56):
    """Enclose half the limiting width using two starts bracketing the small root."""
    if m<1:
        raise ValueError("positive number of double steps required")
    bits = 8*m+16
    a,b = F(1,64),F(1,40)
    left = directed(a,2*m,bits,upper=False)
    right = directed(b,2*m,bits,upper=True)
    high = directed(a,2*m+1,bits,upper=True)
    low = directed(b,2*m+1,bits,upper=False)
    return (symmetric(right)-symmetric(low))/2,(symmetric(left)-symmetric(high))/2


def interval(g, ports, depth):
    """Deletion tree, excluding the other marked endpoint in each odds query."""
    visits = 0
    def rec(x, deleted, d):
        nonlocal visits
        visits += 1
        if not d:
            return F(1,64),F(1)
        gone = deleted | {x}
        lo = hi = F(1)
        for v in g[x]:
            if v not in gone:
                a,b = rec(v,gone,d-1)
                lo /= 1+b
                hi /= 1+a
                gone.add(v)
        return lo,hi
    x,y = ports
    l1,u1 = rec(x,{y},depth)
    l2,u2 = rec(y,{x},depth)
    return (1/(1+u1+u2),1/(1+l1+l2)),visits


def radius(n):
    j = 1
    while 6**j<=n:
        j += 1
    return j


@dataclass(frozen=True)
class Decision:
    bounds: MarkerBounds
    depth: int
    visits: int

    def coin(self,model):
        return self.bounds.coin(model)


def decide(triples, marker):
    """Acquire the edge and return a certified two-name rule on the unit image."""
    f = RotationFactors(triples,marker)
    g = nx.Graph(f.edges)
    c = len(f.tables)
    ports,states = f.tables[f.at]
    if (len(f.edges)!=c or len(g)!=f.circuits or g.number_of_edges()!=c
            or not checked(g,2,7) or marker not in states[0,0][0]):
        raise ValueError("need a simple unit graph, degrees 2 to 7, and rotation 00")
    lower,_ = precision()
    j = radius(len(g))
    stop = 32*j+48
    visits = 0
    for d in range(stop+1):
        (a,b),used = interval(g,ports,d)
        visits += used
        if not d:
            outer = a,b
        if d==stop or (b-a)/2+F(2,1<<(12*c+12))<=lower:
            info = MarkerBounds("00",(F(1),F(1)),tuple(g.degree(u)-1 for u in ports),
                                outer,(a,b),c)
            return Decision(info,d,visits)


def two_names(model,rng):
    """ReceivedJoin with its actual inversion, bundle count and temperature."""
    return decide(model.triples,model.marker).coin(model).draw(rng)


@dataclass(frozen=True)
class Amplifier:
    extra: int
    small: F
    large: F
    slack: F

    def count(self,graph,relative,failure,query):
        """query returns the number of ones after undoing the physical sign."""
        cut = (self.small+self.large)/2
        def compare(job,trials):
            batches = trials//1152
            assert trials==1152*batches
            fresh = ceil(2*batches/self.slack**2)
            larger = replace(job,levels=job.levels+self.extra)
            hits = query(larger,fresh)
            return trials if hits>=fresh*cut else 0
        return estimate(graph,relative,failure,compare)


def calibrate(slack):
    """slack is a positive lower bound on limiting half-width minus sampler TV."""
    slack = F(slack)
    if not 0<slack<=F(1,3):
        raise ValueError("a positive error margin is required")
    k = 3+ceil(128/slack).bit_length()
    bits = 8*k+16
    x = directed(F(1,32),2*k,bits,upper=True)
    y = directed(F(4,5),2*k,bits,upper=False)
    small,large = symmetric(y),symmetric(x)
    _,top = precision(k)
    assert (large-small)/2>top-slack/4
    return Amplifier(2*k,small,large,slack)
