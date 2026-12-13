"""Finite certificates for the seven/eight radius change under the connected reduction."""

from fractions import Fraction as F
from itertools import product

import networkx as nx

from check_correlated_parity_intervals_on_degree_six_graphs import maximal_intervals
from check_opposed_centers_on_growing_prism_graphs import observed_layers
from check_two_genuine_marked_edges_against_an_old_prism_endpoint import localize
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import (
    calibration, count_general, invert, rooted_graph, two_layers,
)
from parity_of_correlated_occupations_on_a_numbered_prism import MarkedShore, affine_mark
from seven_or_eight_matched_layers_at_a_prism_edge import (
    D,HIGH,LOW,MID,SLACK,BAND,attached,ball,edge_interval,fan,fan_counts,interval_step,
)
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


def two_ends():
    frontier=[(D//32,D)]
    for depth in range(8):
        partial=[(D,D)]
        total=partial.copy()
        for j in range(5):
            partial=list(maximal_intervals(interval_step(x,y,l,u)
                                           for x,y in partial for l,u in frontier))
            total+=partial
        frontier=list(maximal_intervals(total))
    best=(0,1)
    for (l,u),(m,v) in product(frontier,repeat=2):
        num=D*(u+v-l-m)
        den=(D+l+m)*(D+u+v)
        assert num*1000<den*499
        if num*best[1]>den*best[0]:
            best=(num,den)
            witness=(l,u,m,v)
    assert len(frontier)==704 and witness==(239,3113,239,3113)
    assert F(*best)/2+F(1,4000)+F(1,65536)<F(1,4)
    print("two ordered ends",len(frontier)**2,witness,F(*best))


def changed_order():
    g=nx.Graph([(0,7),(0,1),(1,2),(1,7),(2,3),(2,5),(2,7),(2,8),
                (4,10),(4,11),(5,6),(5,9),(7,9),(7,11),(8,11)])
    m={0,1}
    p=dict(enumerate([2,7,6,8,1,0,10,5,9,4,3,11]))
    h=nx.relabel_nodes(g,p)
    t={p[v] for v in m}
    a=edge_interval(ball(g,m,8),m,8)
    b=edge_interval(ball(h,t,8),t,8)
    independent=[s for s in range(1<<len(g)) if all(not(s>>i&s>>j&1) for i,j in g.edges())]
    actual=F(sum(bool(s&3) for s in independent),len(independent))
    assert a!=b and a[0]<=actual<=a[1] and b[0]<=actual<=b[1]
    assert nx.vf2pp_is_isomorphic(ball(g,m,8),ball(h,t,8),node_label="marked")
    print("interior collision and different numeric order",actual,a,b)


def deep():
    assert SLACK==F(21,200000) and F(1,1<<BAND)<SLACK/4
    for depth,blocked in product((7,8),(False,True)):
        total,odd=fan_counts(depth,blocked)
        if depth==7:
            assert 100000*odd < 10232*total
        else:
            assert 100000*odd > 60253*total
        print("height, attachment, mass bits, truncated rate",depth,blocked,total.bit_length(),
              (10**12*odd)//total)
    assert HIGH-MID==MID-LOW==SLACK+F(1,4)
    # Full-height transfer calculation on two attached triangles. No physical files at that height.
    values=[]
    for k in (0,1):
        val=(4<<k)**2*attached(8,2,F(3,4<<k))
        assert val.denominator==1
        values.append(int(val))
    assert invert(3,2,*values,evaluate=lambda n,t:attached(8,n,t))==(F(3,4),4)
    assert attached(7,0,1)<values[0]<values[1]
    print("restored from full-height integer masses",list(map(int.bit_length,values)))


def small_fans():
    # Compare a fully materialized branching family with the integer recurrence.
    for h in (1,2,3):
        g,v=fan(h)
        assert nx.is_tree(g) and len(g)==(5**(h+1)-1)//2
        assert nx.shortest_path_length(g,0,v)==h
        assert nx.vf2pp_is_isomorphic(ball(g,{0,1},h),ball(fan(h+1)[0],{0,1},h),node_label="marked")
        assert 2*fan_counts(h,True)[0]>=fan_counts(h,False)[0]
    for extra in (0,1):
        g=rooted_graph(nx.path_graph(2),0,2,extra,attachment=lambda:fan(2))
        h=calibration(5,attachment=lambda:fan(1))
        job=two_layers(g,h)
        law,olds,rows=observed_layers(job)
        for i,old in enumerate(olds):
            sh=MarkedShore(law,old,rows)
            marks,c=affine_mark(sh,sum(1<<v for v in job.taps),0)
            assert not c and nx.is_isomorphic(sh.graph,(g,h)[i])
            assert nx.is_isomorphic(ball(sh.graph,marks,1),fan(1)[0])
            count=ThreeFillShore(law,old,localize(law,old,rows)).count
            expected=attached(1,5,1) if i else (3<<extra)**2*attached(2,2,F(2,3<<extra))
            assert count==job.common*expected
    print("full materialized trees through height four and two registered logical probes")


def pieces():
    calls=[]
    def estimate(g,v,eps,failure,sampler,rng,*,decorated):
        assert nx.is_connected(g) and g.degree(v)<=5
        calls.append((len(g),eps,failure))
        return sum(all(not (w>>a&w>>b&1) for a,b in g.edges())
                   for w in (sum(1<<j for i,j in enumerate(g) if t>>i&1) for t in range(1<<len(g))))
    for g,count in ((nx.complete_graph(7),8),(nx.complete_bipartite_graph(6,6),127),
                    (nx.disjoint_union(nx.path_graph(4),nx.complete_graph(7)),64)):
        assert count_general(g,F(1,10),F(1,4),None,None,root_estimator=estimate)==count
    print("proper pieces with spare root",len(calls))


if __name__=="__main__":
    two_ends()
    changed_order()
    deep()
    small_fans()
    pieces()
