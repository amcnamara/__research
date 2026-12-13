"""Joint comparison, exact counts, acquisition boundaries and the noisy binary search."""

from fractions import Fraction as F
from itertools import product
from random import Random

import networkx as nx

from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_the_bipartite_marker_on_one_numbered_prism_frame import bis
from reading_bipartite_counts_at_one_both_absent_rotation import (
    BipartiteRotation,counts,estimate_count,from_thresholds,mirror,parameters,reduced)
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from two_route_marker_odds_without_counting_prism_completions import marker_bounds,signed_coin
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def inspect(g,r,t,d,*,pad=None,inverted=True):
    edges = mirror(g,r,t,d,pad=pad)
    network = nx.Graph(edges)
    assert nx.is_bipartite(network) and nx.is_connected(network)
    network.remove_edge(0,1)
    assert nx.number_connected_components(network)==2
    src = unit_contacts(edges,inverted=inverted)
    triples,marker = recover(src.program)
    model = BipartiteRotation(triples,marker)
    assert len(model.tables)==len(edges)
    assert len(model.graph)==len(network)==model.circuits
    assert set(model.weights.values())=={(1,1)}
    assert all(model.graph.degree(i)==1+(d or t) for i in model.ports)
    active,other = reduced(g)
    z = bis(g)>>(len(g)-len(active)-len(other))
    raw = counts(z,len(active),r,t,d)
    return src,model,raw


def small():
    rng = Random(514)
    tests = labels = 0
    for mask in range(1,16):
        g = nx.empty_graph(5)  # Always include a removed isolate.
        g.add_edges_from(e for i,e in enumerate(product(range(2),(2,3))) if mask>>i&1)
        for d,t in product((0,1,4),(1,2)):
            for inverted in (False,True):
                src,m,raw = inspect(g,1,t,d,pad=2,inverted=inverted)
                got,draw = m.conditioned(bis)
                assert got==raw
                prev = RoutedLatin(m.triples,m.marker)
                assert got==prev.counts()
                for _ in range(3):
                    w = draw(rng)
                    assert prev.verify(w)
                    labels += 1
                assert src.program.inverted==inverted
                tests += 1
    print("mirrored calibrations, independent labelled draws",tests,labels,flush=True)
    for edges,at in [(((0,1),(1,2),(2,0)),0),(((0,1),(0,1)),1)]:
        case = unit_contacts(edges)
        try:
            BipartiteRotation(case.triples,at)
        except ValueError:
            continue
        raise AssertionError("accepted a triangle or the wrong rotation")


def held(cycle,r,t,d):
    before = None
    for j in range(2):
        g = nx.complete_bipartite_graph(3,3) if j else nx.Graph([(0,3),(1,4),(2,5)])
        if cycle:
            g = nx.disjoint_union(nx.cycle_graph(6),g)
        src,m,raw = inspect(g,r,t,d)
        p = F(raw[0],sum(raw))
        try:
            result = RoutedLatin(m.triples,m.marker)
        except ValueError as e:
            assert cycle and "no pendant or twin" in str(e)
        else:
            assert not cycle and result.counts()==raw
        bounds = marker_bounds(m.triples,m.marker)
        assert bounds.kind=="00" and bounds.degree==(d or t,)*2
        n = 76*((3+27*src.program.m+5)//6)
        q_bound = F(1,1<<(7*(2*n+31)))
        mid = signed_coin(bounds,True,n,q_bound).probability()
        if cycle:
            assert abs(p-mid)>F(1,4)+F(1,128)
        print("cycle, r, t, d, Z, cells, XOR, earlier coin",cycle,r,t,d,bis(g),len(m.tables),
              round(float(p),10),round(float(mid),10),flush=True)
        if before is not None:
            other,x = before
            assert src.default==other.default and src.program.default==other.program.default
            assert len(src.contacts)==len(other.contacts) and abs(x-p)>F(1,2)+F(1,40)
        before = src,p


def search():
    # Test every comparison in the threshold algorithm. The answer is allowed
    # to vary adversarially throughout the middle band, even for exact ties.
    checks = calls = 0
    assert estimate_count(nx.empty_graph(9),F(1,2),F(1,8),None)==512
    for d in (0,4):
        for n,power,eps in [(1,F(3,2),F(1,2)),(3,F(18,8),F(1,9)),
                            (3,F(8),F(1,5)),(4,F(1),F(1,3)),(3,F(27,8),F(1,32))]:
            slack = F(1,36)
            b,r,trials = parameters(n,eps,F(1,8),slack,d)
            both = power**r
            for flip in (0,1,None):
                seen = set()
                def factory(copies,t,pad):
                    nonlocal calls
                    assert copies==r and pad==r*n and t not in seen
                    seen.add(t)
                    above = both>=1<<(t+b)
                    below = both*(1<<b)<=1<<t
                    q0,q1 = counts(power,0,r,t,d)
                    prob = F(q0,q0+q1)
                    if above or below:
                        target = F(1,3)+(F(1,(1<<d)+2) if d else 0)
                        assert (prob>target)==(above==(d==0))
                        assert abs(prob-target)>F(1,4)+F(1,72)
                    signal = int(above==(d==0))
                    bit = signal if above or below else (flip if flip is not None else t%2)
                    def send():
                        nonlocal calls
                        calls += 1
                        return bit
                    return send
                start = calls
                got = from_thresholds(n,eps,F(1,8),factory,slack=slack,d=d)
                assert len(seen)<=(n*r).bit_length() and calls-start==trials*len(seen)
                assert (1-eps)*power<=got<=(1+eps)*power
                checks += 1
    print("searches, synthetic XOR decisions",checks,calls,flush=True)


if __name__=="__main__":
    small()
    search()
    held(False,12,16,0)
    held(False,24,32,4)
    held(True,18,45,4)
