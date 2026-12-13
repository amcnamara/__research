"""Independent census, finite equal neighborhoods and repriced comparison calls."""

from fractions import Fraction as F
from math import ceil

import networkx as nx

from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_unit_degree_seven_at_a_both_absent_prism_rotation import (
    certified,exact,vacancy,whole)
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import weighted_bounds
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from the_error_threshold_at_seven_contacts_per_prism_flag import (
    calibrate,checked,decide,directed,interval,precision,radius,symmetric)
from two_route_marker_odds_without_counting_prism_completions import marker_bounds,signed_coin
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def binary(x):
    return F(1,1<<x)


def scalar():
    assert F(1,40)>(1+(1+F(1,40))**-6)**-6
    for v in (F(1,32), (1+F(4,5))**-6):
        assert directed(v,4,64,upper=True)<F(1,40)
    lo,hi = precision()
    assert F("0.2953374448633902")-F("1e-16")<lo<=hi<F("0.2953374448633903")
    assert hi-lo<F("6e-26")
    print("half-width, enclosure width",float(lo),float(hi-lo))
    for k in range(1,17):
        a,b = precision(k)
        assert a<=lo<=hi<=b
    for power in (4,8,14,24,48,120):
        slack = binary(power)
        amp = calibrate(slack)
        assert (amp.large-amp.small)/2>precision(max(56,power+16))[1]-slack/4
        print("slack 2^-j, extra levels",power,amp.extra)


def atlas():
    # Use the actual order of each neighborhood rather than an independent tree model.
    graphs = edges = tests = 0
    for g in nx.graph_atlas_g():
        if not checked(g,2,7):
            continue
        graphs += 1
        words = [w for w in range(1<<len(g))
                 if all(not ((w>>u)&(w>>v)&1) for u,v in g.edges)]
        for u,v in g.edges():
            edges += 1
            z = sum(not (((w>>u)|(w>>v))&1) for w in words)
            p = F(z,len(words))
            previous = 0,1
            for h in (0,1,2,3):
                (a,b),_ = interval(g,(v,u),h)
                assert previous[0]<=a<=p<=b<=previous[1]
                previous = a,b
                tests += 1
            assert a==b==p if len(g)<=4 else b-a<2*F(295,1000)
    print("atlas graphs, edges, interval checks",graphs,edges,tests)


def holes():
    """Locate the first incomplete node after ordered deletions."""
    def find(g,u,v):
        layer = [(u,{v})]
        for d in range(2*radius(len(g))):
            nxt = []
            for w,prior in layer:
                kids = [x for x in g[w] if x not in prior]
                if len(kids)<6:
                    return d
                assert len(kids)==6
                gone = prior | {w}
                for x in kids:
                    nxt.append((x,gone))
                    gone = gone | {x}
            layer = nxt
        raise AssertionError("no hole before 2j")
    for g in (nx.complete_graph(8),nx.complete_bipartite_graph(7,7),
              nx.hoffman_singleton_graph(),nx.random_regular_graph(7,202,seed=13)):
        depths = [find(g,u,v) for u in g for v in g[u]]
        assert len(depths)==7*len(g) and max(depths)<2*radius(len(g))
        print("order, roots, first hole depth range",len(g),len(depths),
              min(depths),max(depths))


def terminal():
    # Center 0 sees six independent six-side terminals. Only the
    # first biclique touches a separate induced C6 through its two-side.
    g = nx.Graph()
    for i in range(6):
        j = 1+8*i
        g.add_edges_from((j+a,j+b) for a,b in nx.complete_bipartite_graph(2,6).edges)
        g.add_edge(0,j+2)
    nx.add_cycle(g,range(49,55))
    g.add_edge(1,49)
    return g


def paired(g,dest,h):
    fresh = nx.Graph()
    def add(d):
        j = len(fresh)
        if not d:
            fresh.add_edges_from((u+j,v+j) for u,v in g.edges)
            return j+dest
        fresh.add_node(j)
        for _ in range(6):
            fresh.add_edge(j,add(d-1))
        return j
    ports = add(h),add(h)
    edges = (ports,*fresh.edges)
    fresh.add_edge(*ports)
    assert checked(fresh,2,7) and nx.is_bipartite(fresh)
    assert nx.shortest_path_length(fresh,*ports)==1
    return fresh,edges


def declined(call,message):
    try:
        call()
    except ValueError as e:
        assert message in str(e)
    else:
        raise AssertionError("the older routine accepted the control")


def far():
    g = terminal()
    roots = 0,12
    odds = []
    for v in roots:
        a,b = exact(g,v)
        odds.append(F(b,a))
        print("terminal, vacant and occupied masses",v,a,b)
    assert odds[0]<F(21,1000) and odds[1]>F(9,10)
    assert directed(F(1,64),10,64,upper=False)>F(23,1000)
    assert directed(F(1,64),3,64,upper=True)<F(9,10)
    low,high = precision()
    for h in (0,1,2,4,8,16,32,64,96):
        # Independent interval routine for all the repeated subtrees.
        lower,upper = sorted(certified(x,h) for x in odds)
        separation = lower[1],upper[0]
        assert (separation[1]-separation[0])/2>high
        if h>=2:
            midpoint = (F(32,33)+F(65,193))/2
            assert separation[1]-midpoint>F(30,100)
        print("same layers, excess half separation",h,float(
            (separation[1]-separation[0])/2-high))
        if h>2:
            continue
        for sign in (False,True):
            first = None
            for dest,x in zip(roots,odds,strict=True):
                graph,edges = paired(g,dest,h)
                p = unit_contacts(edges,inverted=sign).program
                rows,mark = recover(p)
                if h<=1:
                    declined(lambda:RoutedLatin(rows,mark),"pendant or twin")
                if h:
                    declined(lambda:weighted_bounds(rows,mark),"more than five")
                ob = marker_bounds(rows,mark)
                decision = decide(rows,mark)
                assert decision.depth>h
                a,b = certified(x,h)
                l,u = decision.bounds.refined
                assert l<=a<=b<=u and (u-l)/2<low
                if h<=1:
                    g0 = graph.copy()
                    g0.remove_edge(*edges[0])
                    component = nx.node_connected_component(g0,edges[0][0])
                    o,e = exact(g0.subgraph(component),edges[0][0])
                    assert a<=symmetric(F(e,o))<=b
                # Check q only against its standard upper bound here.
                n = 76*ceil(F(3+27*p.m,6))
                q = binary(14*n+217)
                old = signed_coin(ob,sign,n,q)
                new = signed_coin(decision.bounds,sign,n,q)
                floor = 1-b if sign else a
                assert abs(new.probability()-floor)+binary(128)<low
                outer,_ = interval(graph,edges[0],h)
                if first is None:
                    first = p,old.probability(),outer
                else:
                    base,earlier,orig = first
                    assert outer==orig and p.m==base.m and p.inverted==base.inverted
                    if h>=2:
                        assert old.probability()==earlier and abs(earlier-floor)<low
                if h==2 and dest==roots[0]:
                    assert abs(old.probability()-floor)>F(30,100)
                print("literal rotation",h,int(sign),dest,len(graph),len(edges),
                      decision.depth,decision.visits,
                      *[round(float(t),9) for t in (floor,old.probability(),new.probability())],
                      flush=True)


def counting():
    oracle_calls = []
    largest = [0,0,0]
    for power,g in ((7,nx.star_graph(6)),(14,nx.cycle_graph(6)),
                    (24,nx.complete_graph(7)),(10,nx.complete_bipartite_graph(6,6))):
        slack = binary(power)
        amp = calibrate(slack)
        # Price all residual estimates at the adverse endpoint of the allowed interval.
        noise = precision()[0]-slack+slack/8
        memo = {}
        for upward in (False,True):
            def query(job,fresh):
                s = job.source
                if id(s) not in memo:
                    memo[id(s)] = s,vacancy(s.graph,s.root)
                x = job.comb.ratio*memo[id(s)][1]
                a,b = certified(x,job.levels)
                assert b-a<binary(90)
                oracle_calls.append(1)
                largest[0] = max(largest[0],job.levels)
                largest[1] = max(largest[1],job.size()[1])
                largest[2] = max(largest[2],fresh)
                if upward:
                    return min(fresh,int((a+noise)*fresh))
                return max(0,ceil((b-noise)*fresh))
            answer = amp.count(g,F(1,20),F(1,100),query)
            z = whole(g)
            assert abs(answer-z)<=z*F(1,20)
            print("source count, slack exponent, upward, estimate",
                  z,power,int(upward),round(float(answer),8))
    print("calls, maximum layers, cells and fresh draws",len(oracle_calls),*largest)


if __name__=="__main__":
    scalar()
    atlas()
    holes()
    far()
    counting()
