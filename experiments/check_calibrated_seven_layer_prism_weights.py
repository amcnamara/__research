"""Exact controls for the promised seven-layer comparison. No sampler for an unknown count."""

from fractions import Fraction as F
from math import isqrt
from random import Random

import networkx as nx

from calibrated_seven_layer_prism_weights import (
    SoftOdds,branch,calibration_estimate,classify,coin,front_estimate,
    interval_from_graphs,mixture,robust_index,
)
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import calibration,rooted_graph
from seven_or_eight_matched_layers_at_a_prism_edge import fan,fan_counts


def integers(j):
    """The independent Fibonacci calibration recurrence, in integer units."""
    def fib(n):
        if n==0:
            return 0,1
        p,q=fib(n//2)
        c,d=p*(2*q-p),p*p+q*q
        return (d,c+d) if n%2 else (c,d)
    a,b=fib(j)
    return b*fan_counts(7,False)[0]+a*fan_counts(7,True)[0]


def crossing(x):
    # Seed only. The two final exact integer comparisons certify this index.
    j=max(0,(x.bit_length()-integers(0).bit_length())*144042//100000)
    while integers(j)<x:
        j+=1
    while j and integers(j-1)>=x:
        j-=1
    return j


def anchored(r,z,w):
    free,blocked=(fan_counts(8,b)[0] for b in (False,True))
    a,b=free*z,blocked*w
    for _ in range(1,r):
        a,b=(a+b)*z,a*w
    return a+b


def ladder(n,twist):
    g=nx.Graph()
    for i in range(n):
        g.add_edge(2*i,2*i+1)
        for j in range(2):
            g.add_edge(2*i+j,2*((i+1)%n)+(j^(twist and i==n-1)))
    return g


def counts(g):
    # Direct include/exclude on labelled vertices.
    if not g:
        return 1
    v=max(g,key=g.degree.__getitem__)
    return (counts(g.subgraph(set(g)-{v}))+counts(g.subgraph(set(g)-{v}-set(g[v]))))


def marked_ball(g,v,r):
    s=nx.single_source_shortest_path_length(g,v,cutoff=r)
    h=g.subgraph(s).copy()
    for w in h:
        h.nodes[w]["label"]=(w==0,w==v,w//2)
    return h


def collision():
    # Both centers in each rung are paired, even when the ball contains the root.
    for length in (4,6,8,10):
        graphs=[ladder(length,b) for b in (False,True)]
        radius=length//2-1
        for i in range(length):
            pairs=[[marked_ball(g,j,radius) for j in (2*i,2*i+1)] for g in graphs]
            assert any(all(nx.is_isomorphic(pairs[0][j],pairs[1][j^f],
                                           node_match=lambda x,y:x==y) for j in (0,1))
                       for f in (0,1))
        values=[(counts(g),counts(g.subgraph(set(g)-{0}))) for g in graphs]
        (z,w),(a,b)=values
        assert z==a+2 and w==b+1
        assert w*a<=b*z and b<=a
        print("paired rung balls",radius,values)
    r=768
    high,low=anchored(r,35,26),anchored(r,33,25)
    assert high*25**r >= low*26**r and high>low<<40
    j=crossing(low<<16)
    assert 0<j<2*(976562+9*r)
    assert low<<16<=integers(j)<=high>>16
    print("identical radius-one histograms, opposite calibrated decisions",r,j,
          low.bit_length(),integers(j).bit_length(),high.bit_length())
    size=2*(976562+9*r)+1
    true_index=j-1
    while integers(true_index)>low:
        true_index-=1
    decisions=bytearray([1])*(true_index+1)+bytearray(size-1-true_index)
    decisions[-1]=1
    assert robust_index(decisions)==true_index+1 and size-1-true_index>1000000
    print("one rogue last high, displacement",size-1-true_index,1)


def adverse():
    tests=0
    for true_count in range(1,14):
        for bits in range(1<<12):
            flags=[(bits>>i)&1 for i in range(12)]
            false=sum(b!=(i<true_count) for i,b in enumerate(flags))
            assert abs(robust_index(flags)-min(true_count-1,11))<=false
            tests+=1
    print("arbitrary errors",tests)


def soft():
    tests=0
    for g in nx.graph_atlas_g():
        if len(g)>6:
            continue
        z=counts(g)
        assert z==(sum(all(not ((w>>i)&(w>>j)&1) for i,j in g.edges)
                      for w in range(1<<len(g))))
        model=SoftOdds(g)
        lo,hi=model.count()
        assert lo<=z<=hi
        tests+=1
    print("arbitrary small counts",tests)
    for g in (nx.complete_bipartite_graph(6,6),nx.complete_graph(7)):
        model=SoftOdds(g)
        lo,hi=model.count()
        z=counts(g)
        assert lo<=z<=hi
        print("degree six",len(g),z,model.depth,model.calls,float(lo),float(hi))


def uncertain():
    r=256
    exterior=nx.Graph([(2*j,2*j+1) for j in range(r)])
    exterior.add_edges_from((2*j,2*j+2) for j in range(r-1))
    calc=SoftOdds(exterior)
    a,b=calc.count()
    mass=anchored(r,2,1)
    sector=front_estimate(5,8,(a,b))
    assert sector.low<=mass<=sector.high
    j=crossing(isqrt(int(sector.low*sector.high)))
    other=calibration_estimate(5,7,j)
    assert other.low==integers(j)
    envelope=mixture(sector,other)
    assert coin(envelope,F(1,4000),Random(9)) is None
    assert 0<j<2*(976562+2*r)
    print("decline at",r,j,calc.calls,calc.depth,tuple(map(float,envelope)))


def full_graph():
    # Real 976562 and 195312 vertex marked graphs. Input to this test begins
    # at the received graph interface, not at a giant numbered clause array.
    g=nx.complete_graph(7)
    g.remove_edge(0,1)
    assert counts(g)==9 and counts(g.subgraph(range(1,7)))==7
    front=rooted_graph(g,0,1,0,attachment=lambda:fan(8))
    back=calibration(0,attachment=lambda:fan(7))
    assert len(front)==976570 and len(back)==195312
    marks={0,1}
    p,stats=interval_from_graphs(((back,marks,1),(front,marks,1)))
    assert stats[:4]==(8,0,1,1)
    assert 100000*p[0]>60253 and 100000*p[1]<60254
    answer=coin(p,F(1,4000),Random(37))
    assert answer is not None
    print("full marked graphs",len(front),len(back),stats,tuple(map(float,p)),answer)
    del front,back
    # The extra contact creates two outgoing edges and must be rejected.
    small=nx.path_graph(6)
    left=rooted_graph(small,0,1,0,1,1)
    left.add_edge(5,len(left)-1)
    try:
        classify(((left,marks,1),(calibration(0,1),marks,1)),1,2)
    except ValueError:
        return
    raise AssertionError("uncertified contact")


if __name__=="__main__":
    for h in (7,8):
        for pin in (False,True):
            assert branch(5,h,pin)==fan_counts(h,pin)
    soft()
    adverse()
    collision()
    uncertain()
    full_graph()
