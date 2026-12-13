"""Connect all unknown copies via one measured path. Invert two tilted path counts."""

from fractions import Fraction as F
from math import ceil,prod

import networkx as nx

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import numbered
from one_edge_in_both_degree_six_prism_shores import two_layers


HIGH=F(5,8)
LOW=F(3,35)
MID=(HIGH+LOW)/2
SLACK=(HIGH-LOW)/2-F(1,4)
BAND=8


def marker(d,leaves):
    if not 1<=d<=5 or not 0<=leaves<=5:
        raise ValueError("degree-six anchor required")
    graph=nx.Graph([(0,1)])
    for v in (0,1):
        for _ in range(d):
            graph.add_edge(v,len(graph))
    for v in range(2,2+2*d):
        for _ in range(leaves):
            graph.add_edge(v,len(graph))
    return graph,(2+2*d if leaves else 2)


def counts(d,leaves,blocked=False):
    """Total, XOR-one count. Blocking fixes only the selected attachment vertex vacant."""
    y=2**leaves
    A=(1+y)**d
    B=y**d
    if not blocked:
        a,b=A,B
    elif leaves:
        a,b=(1+y//2)*(1+y)**(d-1),B//2
    else:
        a,b=A//2,1
    odd=A*b+a*B
    return a*A+odd,odd


def rooted_graph(graph,root,r,extra,d=5,leaves=5,*,attachment=None):
    if (root not in graph or graph.degree(root)>5 or not nx.is_connected(graph)
            or max(dict(graph.degree()).values())>6 or graph.is_multigraph() or graph.is_directed()
            or nx.number_of_selfloops(graph) or r<1 or extra not in (0,1) or not leaves):
        raise ValueError("need an attachable root, connected degree-six graph and a positive copy count")
    numbered_graph=nx.convert_node_labels_to_integers(graph)
    index=list(graph).index(root)
    g,last=marker(d,leaves) if attachment is None else attachment()
    for _ in range(r):
        x=len(g)
        g.add_edge(last,x)
        last=x
        if extra:
            g.add_edge(x,len(g))
        base=len(g)
        g.add_nodes_from(range(base,base+len(graph)))
        g.add_edges_from((base+i,base+j) for i,j in numbered_graph.edges())
        g.add_edge(x,base+index)
    return g


def calibration(j,d=5,*,attachment=None):
    if j<0:
        raise ValueError("negative path length")
    g,last=marker(d,0) if attachment is None else attachment()
    for _ in range(j):
        v=len(g)
        g.add_edge(last,v)
        last=v
    return g


def path_value(size,activity,d=5,leaves=5,*,odd=False):
    """Independent-set polynomial, with the first occupied vertex blocking the attachment."""
    return path_sum(size,activity,counts(d,leaves)[odd],counts(d,leaves,True)[odd])


def path_sum(size,activity,vacant,blocked):
    if not size:
        return vacant
    taken=blocked*activity
    for _ in range(size-1):
        vacant,taken=vacant+taken,vacant*activity
    return vacant+taken


def calibration_count(j,d=5,*,odd=False):
    return path_value(j,1,d,0,odd=odd)


def forecast(size,z,removed,extra,d=5,leaves=5,*,odd=False):
    return (z<<extra)**size*path_value(size,F(removed,z<<extra),d,leaves,odd=odd)


def invert(n,r,plain,leaf,d=5,leaves=5,*,evaluate=None):
    """Project odds to [1/2,1], then round an r-th root down on the grid 1/r."""
    if min(plain,leaf,r)<=0:
        raise ValueError("positive mass and copies required")
    def phi(t):
        return path_value(r,t,d,leaves) if evaluate is None else evaluate(r,t)
    lo,hi=r,2*r
    while lo<hi:
        m=(lo+hi)//2
        t=F(m,2*r)
        if phi(t)*leaf < (plain << r)*phi(t/2):
            lo=m+1
        else:
            hi=m
    estimated=F(lo,2*r)
    value=phi(estimated)
    target=plain*r**r*value.denominator
    a,b=0,(r<<n)+1
    while b>a+1:
        m=(a+b)//2
        if m**r*value.numerator<=target:
            a=m
        else:
            b=m
    return estimated,F(a,r)


def approximate_root(graph,root,eps,failure,sampler,rng,*,decorated=False,
                     anchors=(None,None),evaluate=None,calibrator=calibration_count,
                     slack=SLACK,midpoint=MID):
    """A fresh pair oracle on the received file is the only unimplemented input."""
    if not (0<eps<1 and 0<failure<1):
        raise ValueError("invalid tolerances")
    r=ceil(F(12000)/eps)
    def read(extra):
        front=rooted_graph(graph,root,r,extra,attachment=anchors[0])
        limit=2*len(front)
        trials=ceil(2*(ceil(2*(limit+1)/failure).bit_length()+1)/slack**2)
        result=calibrator(0)
        for j in range(limit+1):
            job=two_layers(front,calibration(j,attachment=anchors[1]))
            data=numbered(job,rng,decorated)
            wins=0
            for _ in range(trials):
                a,b=sampler(*data)
                wins+=a^b
            if F(wins,trials)>midpoint:
                result=calibrator(j)
        return result
    return invert(len(graph),r,read(0),read(1),evaluate=evaluate)[1]


def count_general(graph,eps,failure,sampler,rng,*,decorated=False,root_estimator=approximate_root):
    """Split only before producing a query. Both graphs inside each query are connected."""
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or any(d>6 for v,d in graph.degree()) or not (0<eps<1 and 0<failure<1)):
        raise ValueError("simple degree-six graph and valid tolerances required")
    n=max(1,len(graph))
    def estimate(piece):
        root=next(v for v in piece if piece.degree(v)<=5)
        return root_estimator(piece,root,F(eps)/(8*n),F(failure)/(2*n),sampler,rng,decorated=decorated)
    def by_parts(h):
        return prod(estimate(h.subgraph(c)) for c in nx.connected_components(h))
    result=1
    for c in nx.connected_components(graph):
        g=graph.subgraph(c)
        if any(d<6 for v,d in g.degree()):
            result*=estimate(g)
        else:
            v=next(iter(g))
            result*=by_parts(g.subgraph(c-{v}))+by_parts(g.subgraph(c-{v}-set(g[v])))
    return result
