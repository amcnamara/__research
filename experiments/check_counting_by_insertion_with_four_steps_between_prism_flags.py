"""Small graphs counted directly, large copied probes by directed bounds."""
from collections import Counter
from fractions import Fraction as F
from math import floor,ceil,prod
from functools import lru_cache

import networkx as nx

from check_arm_layers_and_root_comparisons_on_weighted_prism_graphs import count
from check_unit_degree_seven_at_a_both_absent_prism_rotation import exact
from degree_six_counts_from_prism_flags_four_steps_apart import (
    Comb,Probe,estimate,factor,inserted,square,tune,
)
from periodic_arms_with_four_steps_between_seven_contact_prism_flags import (
    C,H,INPUT,S,calibration,children,parent,
)
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def field_check():
    l,h = F(1,6),F(5,6)
    intervals = [(F(5,7)**j/(1+h),F(5,7)**j/(1+l)) for j in range(5)]
    assert intervals[-1][0]<=l<h<=intervals[0][1]
    assert all(v>=x for (x,_),(_,v) in zip(intervals,intervals[1:]))
    assert intervals[2][0]<=F(285,1000)
    a,b = F(283,1000),F(2874,10000)
    assert b-a<F(1,200) and (1+b)**-5<a<b<(1+a)**-5
    assert 5/(1+b)**6>F(109,100)
    low,high = int(a*S),int(b*S)
    for _ in range(80):
        low,high = parent(*([(low,high)]*5))
    assert low<INPUT[0] and high>INPUT[1]
    print("80 steps",low,high,"on grid",S)
    for k in range(101):
        target = F(28500+287*k,100000)
        field = tune(target,F(1,10000))
        g = nx.Graph()
        r = field.add(g)
        x,y = exact(g,r)
        assert F(y,x)==field.ratio and g.degree(r)<=4 and max(dict(g.degree).values())<=6
    lo,hi = calibration()
    assert (hi-lo)/2-F(1,4)-F(1,1<<20)>F(1,5000)
    print("fields",101,"threshold slack",float((hi-lo)/2-F(1,4)-F(1,1<<20)))


def literal():
    # A reduced connector on an actual comb and a four-cycle probe.
    for a,c in [(1,0),(0,2),(0,4)]:
        job = Probe(nx.cycle_graph(4),0,Comb((0,)),a,c)
        edges = job.contacts()
        g = nx.Graph(edges)
        x,y = edges[0]
        hot = [v for v,d in g.degree if d==7]
        dist = min((nx.shortest_path_length(g,i,j) for i in hot for j in hot if i<j),
                   default=None)
        assert dist is None or dist>=4
        if c==4:
            assert dist==4
        g.remove_edge(x,y)
        odds = []
        for v in x,y:
            u,w = exact(g.subgraph(nx.node_connected_component(g,v)),v)
            odds.append(F(w,u))
        p = 1/(1+sum(odds))
        l,h = predicted(job)
        assert l<=p<=h
        print("explicit",a,c,job.size(),len(hot),dist,"membership",float(p))
        if c<=2:
            for inv in (True,False):
                data = unit_contacts(edges,inverted=inv)
                graph = RotationFactors(data.triples,data.marker)
                assert len(graph.edges)==len(edges) and graph.circuits==len(g)
                assert all(x==y for x,y in graph.weights.values())
                assert data.program.inverted==inv


def children_bound(terms):
    lo,hi = zip(*terms)
    return (prod(1+x for x in hi)**-1,prod(1+x for x in lo)**-1)


@lru_cache(None)
def observed(edges,root):
    g = nx.Graph(edges)
    return F(count(g,[root]),count(g))


def predicted(job):
    # Deliberately a different grid and outward (rather than inward) rounding.
    top = 1<<112
    def down(x):
        return F(floor(x*top),top)
    def up(x):
        return F(ceil(x*top),top)
    def rec(children):
        lo,hi = children_bound(children)
        return down(lo),up(hi)
    x = observed(tuple(job.graph.edges),job.root)*job.field.ratio
    l,u = down(x),up(x)
    # Use the integer grid directly for the many repeated ordinary levels.
    a,b = int(l*top),int(u*top)
    for _ in range(job.amplifier):
        a,b = top**6//(top+b)**5,-(-top**6//(top+a)**5)
    r = ((F(a,top),F(b,top)),)*4
    for i in range(job.connector,0,-1):
        r = tuple(rec([r[t] for t in row]) for row in children(i))
    return 1/(1+r[H][1]+r[C][1]),1/(1+r[H][0]+r[C][0])


def series():
    stats = Counter()
    work = []
    def biased(direction):
        def response(job,trials):
            a,b = predicted(job)
            assert b-a<F(1,1<<40)
            bound = F(1,4)+F(1,1<<20)
            if direction>0:
                hits = min(trials,floor((a+bound)*trials))
            else:
                hits = max(0,ceil((b-bound)*trials))
            stats[direction] += 1
            if len(work)<3 or job.amplifier>work[-1][0]:
                work.append((job.amplifier,trials,job.size()[1]))
            return hits
        return response
    for g in (nx.complete_graph(7),nx.complete_bipartite_graph(6,6),
              nx.disjoint_union(nx.complete_graph(7),nx.complete_graph(7)),
              nx.random_regular_graph(6,10,seed=25)):
        z = count(g)
        actual = []
        h = factor(g)
        for u,v in g.edges:
            if h.has_edge(u,v):
                continue
            old = count(h)
            j = square(h,v)
            val = inserted(F(count(h,[u]),old),F(count(h,[v]),old),F(count(j,[u]),count(j)))
            h.add_edge(u,v)
            assert val==F(count(h),old)
            stats["insertion"] += 1
        for direction in (-1,1):
            approx = estimate(g,F(1,10),F(1,50),biased(direction))
            assert abs(approx-z)<F(z,10)
            actual.append(float(approx))
        print("estimate",len(g),z,*actual,flush=True)
    print("tests",dict(stats),"vacancies",observed.cache_info(),"copy depth,trials,cells",work[-1])


if __name__=="__main__":
    field_check()
    literal()
    series()
