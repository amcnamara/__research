"""At seven matching layers calibrate both connected counts. At eight use one local interval."""

from fractions import Fraction as F
from functools import lru_cache,partial

import networkx as nx

from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import (
    approximate_root, count_general, path_sum,
)
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from parity_of_correlated_occupations_on_a_numbered_prism import ParityReference


D=4096
HIGH=F(60253,100000)
LOW=F(10232,100000)
SLACK=(HIGH-LOW)/2-F(1,4)
MID=(HIGH+LOW)/2
BAND=16


def fan(height):
    """A uniform generator, with about one million vertices for height eight."""
    if height<1:
        raise ValueError("nonempty branching layers required")
    g=nx.Graph([(0,1)])
    start,end=0,2
    for _ in range(height):
        for v in range(start,end):
            for _ in range(5):
                g.add_edge(v,len(g))
        start,end=end,len(g)
    return g,start


@lru_cache(None)
def fan_counts(height,blocked):
    """Integer count and odd count with one specified leaf free or pinned vacant."""
    a=b=c=1
    d=int(not blocked)
    for _ in range(height):
        c,d=(c+d)*(a+b)**4,c*a**4
        a,b=(a+b)**5,a**5
    odd=a*d+b*c
    return a*c+odd,odd


def attached(height,size,activity):
    return path_sum(size,activity,fan_counts(height,False)[0],fan_counts(height,True)[0])


def seven_query_count(graph,eps,failure,sampler,rng,*,decorated=False):
    """Polynomial comparison, conditional on a quarter pair sampler. Large fixed constants."""
    estimate=partial(approximate_root,anchors=(partial(fan,8),partial(fan,7)),
                     evaluate=partial(attached,8),calibrator=partial(attached,7,activity=1),
                     slack=SLACK,midpoint=MID)
    return count_general(graph,eps,failure,sampler,rng,decorated=decorated,root_estimator=estimate)


def ball(graph,marks,radius):
    if (not marks or len(marks)!=2 or not graph.has_edge(*sorted(marks)) or
            any(d>6 for v,d in graph.degree())):
        raise ValueError("expected a marked edge and maximum degree six")
    close=nx.multi_source_dijkstra_path_length(graph,set(marks),cutoff=radius,weight=None)
    local=graph.subgraph(close).copy()
    nx.set_node_attributes(local,{v:int(v in marks) for v in local},"marked")
    return local


def interval_step(x,y,l,u):
    return x*D//(D+u),(y*D+D+l-1)//(D+l)


def truncated_odds(graph,v,deleted,depth):
    """The leaf deliberately ignores the unseen exterior, including its degree."""
    if not depth:
        return D//32,D
    removed=deleted|{v}
    x=y=D
    for w in sorted(set(graph[v])-deleted):
        l,u=truncated_odds(graph,w,removed,depth-1)
        x,y=interval_step(x,y,l,u)
        removed=removed|{w}
    return x,y


def edge_interval(local,marks,depth):
    (l,a),(m,b)=[truncated_odds(local,v,marks-{v},depth) for v in sorted(marks)]
    return F(l+m,D+l+m),F(a+b,D+a+b)


def common_probability(model,pair):
    """Check a rooted isomorphism, transport the first order in the proof, price just once."""
    if model.fiber.logical_count*model.law.q>F(1,4000):
        raise ValueError("hot mass too large")
    first=None
    for sh,(marks,offset,_) in zip(model.shores,model.inspect(pair,price=False),strict=True):
        if offset or not nx.is_connected(sh.graph):
            raise ValueError("need a connected graph and a common zero offset")
        here=ball(sh.graph,marks,8)
        if first is None:
            first=here
            support=marks
        elif not nx.vf2pp_is_isomorphic(first,here,node_label="marked"):
            raise ValueError("different induced eight-layer neighborhoods")
    lo,hi=edge_interval(first,support,8)
    if hi-lo>=F(499,1000):
        raise ArithmeticError("outside the certified two-root envelope")
    return (lo+hi)/2


def draw_eight(model,pins,pair,rng):
    if (len(pair)!=2 or len(set(pair))!=2 or not set(pair).isdisjoint(pins)
            or any(not set(pair).isdisjoint(p) for p,b in model.observed)):
        raise ValueError("two untouched unpinned exterior names required")
    p=common_probability(model,pair)
    first=NamedParityFiber(model.native,model.ref,model.observed+(((pair[0],),0),))
    if first.logical!=model.fiber.logical or 2*first.lift_count!=model.fiber.lift_count:
        raise ValueError("the first name must be fair on every logical fiber")
    a=rng.getrandbits(1)
    return a,a^int(rng.getrandbits(16)<(p.numerator<<16)//p.denominator)


def sample_at_eight(printed,pins,observations,pair,rng,*,weight=None):
    model=ParityReference(NumberedCyclicSAT(printed),pins,observations,weight=weight)
    return draw_eight(model,pins,pair,rng)
