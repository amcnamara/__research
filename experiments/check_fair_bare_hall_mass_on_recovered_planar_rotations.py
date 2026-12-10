"""Verify every switch state against raw matching and the independently reconstructed plane graph."""

from collections import Counter
from fractions import Fraction
from random import Random

import networkx as nx

from blind_square_completions_on_components_of_four_vertices import edge_mask, missing_edges
from check_circulation_and_disjoint_paths_on_fixed_hall_hosts import physical_scores
from check_named_hall_cuts_with_one_unmatched_pair import legal
from planar_reliability_from_bare_hall_permissions import (
    BareHallReliability, contracted, orbits, square_ports, write_corners,
)


def plane_rotations(graph):
    edges = tuple(sorted(tuple(sorted(e)) for e in graph.edges()))
    ok,embedding = nx.check_planarity(graph)
    assert ok
    dart = {(u,v):2*j for j,(u,v) in enumerate(edges)}
    dart.update({(v,u):2*j+1 for j,(u,v) in enumerate(edges)})
    return [tuple(dart[u,v] for v in embedding.neighbors_cw_order(u)) for u in sorted(graph)]


def marked(rotations, s, t):
    rho = [-1]*sum(map(len,rotations))
    for vs in rotations:
        for a,b in zip(vs,vs[1:]+vs[:1],strict=True):
            rho[a] = b
    faces,labels = orbits([d^1 for d in rho])
    return next((a,b) for a in rotations[s] for b in rotations[t] if labels[a] == labels[b])


def path_parallel(length):
    edges = [(i,i+1) for i in range(length)] + [(length,length+1)]*2
    rotation = [[] for _ in range(length+2)]
    for e,(u,v) in enumerate(edges):
        rotation[u].append(2*e)
        rotation[v].append(2*e+1)
    return rotation


def raw_trace(rotations, first, second, *, certificate=True):
    n,y = write_corners(rotations,first,second)
    chart = BareHallReliability(n,y)
    assert (chart.reason is None) == certificate
    assert chart.corners == (first,second)
    fixed_edges = list(missing_edges(n,y))
    actual,ideal,disagreements = 0,0,0
    rows,cols = square_ports(n)
    for bits in range(1 << chart.h):
        pairs = [(r,cols[d ^ (bits >> (d//2) & 1)]) for d,r in enumerate(rows)]
        raw = nx.Graph()
        raw.add_nodes_from(range(2*n))
        raw.add_edges_from((i,n+j) for i,j in fixed_edges+pairs)
        deficient = len(nx.bipartite.maximum_matching(raw,top_nodes=range(n))) < 2*n
        assert chart.same_boundary(bits) == deficient
        out = chart.named(bits)
        assert (out is not None) == deficient
        if out:
            assert out[0] == edge_mask(n,pairs) and legal(n,y&~out[0],out[1])
        # An independent path query on the supplied original vertex rotations.
        idx = {d:v for v,ds in enumerate(rotations) for d in ds}
        old = nx.Graph()
        old.add_nodes_from(range(len(rotations)))
        old.add_edges_from((idx[2*e],idx[2*e+1]) for e in range(len(idx)//2) if bits>>e & 1)
        connected = nx.has_path(old,idx[first],idx[second])
        actual += deficient
        ideal += connected
        disagreements += (deficient != connected)
        if certificate:
            assert deficient == connected
    print("Actual bare/saturated ranks, original percolation, disagreements, recovered genus and rejection",
          n,1 << chart.h,actual,ideal,disagreements,chart.twice_genus,chart.reason,flush=True)
    return chart,y,actual,disagreements


def series_parallel(v,edges,s,t,relative_error,failure):
    """Exact polynomial estimate on series-parallel residuals; all edge coins are fair."""
    if s == t:
        return Fraction(1)
    adj = {u:{} for u in range(v)}
    def add(a,b,p):
        if a != b:
            old = adj[a].get(b,0)
            adj[a][b] = adj[b][a] = old+p-old*p
    for u,w in edges:
        add(u,w,Fraction(1,2))
    while True:
        u = next((x for x,neighbors in adj.items() if x not in (s,t) and len(neighbors) <= 2),None)
        if u is None:
            break
        near = list(adj.pop(u).items())
        for a,_ in near:
            del adj[a][u]
        if len(near) == 2:
            (a,p),(b,q) = near
            add(a,b,p*q)
    if set(adj)-{s,t}:
        raise ValueError("residual is outside this exact series-parallel control")
    return adj[s].get(t,Fraction(0))


def exact_prefix_law(chart, relative=Fraction(0)):
    weights = {():Fraction(1)}
    for e in range(chart.h):
        next_weights = {}
        for prefix,prob in weights.items():
            mass = []
            for b in (0,1):
                residual = contracted(chart.vertices,chart.edges,chart.source,chart.sink,prefix+(b,))
                mass.append(series_parallel(*residual,0,0))
            mass = [mass[0]*(1-relative),mass[1]*(1+relative)]
            for b,q in enumerate(mass):
                if q:
                    next_weights[prefix+(b,)] = prob*q/sum(mass)
        weights = next_weights
    uniform = Fraction(1,len(weights))
    tv = sum(abs(q-uniform) for q in weights.values())/2
    assert tv <= 3*chart.h*relative
    if not relative:
        assert set(weights.values()) == {uniform}
    assert all(chart.same_boundary(sum(b << j for j,b in enumerate(s))) for s in weights)
    return len(weights)


def asymmetric_reports():
    path = [(0,), (1,2), (3,4), (5,)]
    c,_,count,_ = raw_trace(path,*marked(path,0,3))
    assert count == 2 and exact_prefix_law(c) == count
    p = [(0,2),(1,3)]
    c,_,count,_ = raw_trace(p,0,3)
    assert count == 12 and exact_prefix_law(c) == count
    wrong,_,count,mismatches = raw_trace(p,0,1,certificate=False)
    assert (count,mismatches) == (8,4)
    try:
        wrong.conditioned(Random(1),series_parallel)
    except ValueError as err:
        assert "different recovered faces" in str(err)
    else:
        raise AssertionError("distinct corners were accepted as cofacial")
    triangle = [(0,5),(1,2),(3,4)]
    c,y,count,_ = raw_trace(triangle,0,2)
    assert count == 10 and exact_prefix_law(c) == count
    assert exact_prefix_law(c, Fraction(1,100)) == count
    g,w = c.named(1)
    rows,cols = square_ports(c.n)
    bad = edge_mask(c.n,zip(rows,cols,strict=True))
    assert c.named(0) is None
    for vertices in (2*c.n+1,2*c.n+2):
        assert physical_scores(c.n,[y,y&~g,y&~bad],w,vertices) == [0,0,1]
    k4 = plane_rotations(nx.complete_graph(4))
    raw_trace(k4,*marked(k4,0,3))
    grid = plane_rotations(nx.grid_2d_graph(2,3))
    raw_trace(grid,*marked(grid,0,5))
    torus = [(0,2,1,3)]
    nonplanar,_,_,_ = raw_trace(torus,0,2,certificate=False)
    assert nonplanar.twice_genus == 2
    # Two marked components have no connecting saturation.
    n,y = write_corners([(0,),(1,),(2,),(3,)],0,2)
    c = BareHallReliability(n,y)
    assert c.constant == 0 and c.conditioned(Random(51),series_parallel) is None
    full = (1 << n*n)-1
    diag = [(i,i) for i in range(n-1)]
    all_cases = BareHallReliability(n,full^edge_mask(n,diag))
    none = BareHallReliability(n,full^edge_mask(n,[(i,i) for i in range(1,n)]))
    assert all_cases.constant == 1 and none.constant == 0
    assert all(all_cases.named(a) is not None and none.named(a) is None for a in range(1 << c.h))


def rare_samples():
    h = 80
    rotation = path_parallel(h)
    n,y = write_corners(rotation,*marked(rotation,0,h+1))
    chart = BareHallReliability(n,y)
    assert chart.reason is None
    exact = chart.estimate_mass(series_parallel)
    assert exact == Fraction(3,1 << (h+2))
    rng = Random(73591)
    counts = Counter()
    calls = 0
    def estimator(*args):
        nonlocal calls
        calls += 1
        return series_parallel(*args)
    for _ in range(192):
        g,w = chart.conditioned(rng,estimator,epsilon=0.01)
        assert legal(n,y&~g,w)
        bits = sum(((g >> (n*chart.rows[d]+chart.cols[d^1])) & 1) << (d//2)
                   for d in range(0,2*chart.h,2))
        assert (bits & ((1 << h)-1)) == (1 << h)-1 and (bits >> h) & 3
        counts[(bits>>h)&3] += 1
    assert set(counts) == {1,2,3} and calls <= 2*chart.h*192
    print("Actual conditioned raw words, fair success mass, nontrivial parallel states, estimator calls",
          n,exact,sorted(counts.items()),calls,flush=True)
    rows,cols = square_ports(n)
    failed = edge_mask(n, ((r,cols[d ^ ((bits^1) >> (d//2) & 1)]) for d,r in enumerate(rows)))
    assert chart.named(bits^1) is None
    for vertices in (2*n+1,2*n+2):
        assert physical_scores(n,[y,y&~g,y&~failed],w,vertices) == [0,0,1]


if __name__ == "__main__":
    asymmetric_reports()
    rare_samples()
