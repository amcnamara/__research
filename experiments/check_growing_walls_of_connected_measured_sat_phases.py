"""Build growing connected relay footprints and audit every gate and congestion on the cubic host."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

import networkx as nx

from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import tune_additive_cutoff
from planar_independent_sets_in_named_buffered_sat_reference_words import triangle_rich_cubic


def ornament(graph, parent):
    p,x,y,z,t = range(len(graph),len(graph)+5)
    graph.add_edges_from(((parent,p),(p,x),(p,y),(x,z),(x,t),(y,z),(y,t),(z,t)))


def cubic_wall(k):
    base = nx.Graph()
    base.add_nodes_from(range(4*k*k))
    cells = {}
    for y in range(k):
        for x in range(k):
            n = 4*(y*k+x)
            cells[x,y] = tuple(range(n,n+4))
            nx.add_cycle(base,cells[x,y])
            if x:
                base.add_edge(cells[x-1,y][0],n+2)
            if y:
                base.add_edge(cells[x,y-1][1],n+3)
    for v in list(base):
        if base.degree[v]==2:
            ornament(base,v)
    assert set(dict(base.degree).values())=={3} and nx.is_planar(base)
    # The disjoint squares contract to every edge of the k-by-k grid.
    for (x,y),cell in cells.items():
        for q in ((x+1,y),(x,y+1)):
            if q in cells:
                assert any(base.has_edge(i,j) for i in cell for j in cells[q])
    return base


def edge_regions(base):
    host = nx.Graph()
    host.add_nodes_from(base)
    spines = {}
    for u,v in base.edges():
        middle = tuple(range(len(host),len(host)+4))
        spines[u,v] = (u,*middle,v)
        nx.add_path(host,spines[u,v])
        for a in middle:
            ornament(host,a)
    rich,_ = triangle_rich_cubic(host)
    assert len(rich)==703*len(base)
    return spines,rich


def native_spine(graph, chain):
    walk = [chain[0]]
    ports = []
    for u,v in zip(chain,chain[1:]):
        (a,b), = [(i,j) for i in graph[u] for j in graph[v] if graph.has_edge(i,j)]
        for mid,out,inward in ((a,u,b),(b,v,a)):
            p, = set(graph[mid])-{out,inward}
            tips = tuple(sorted(set(graph[p])-{mid}))
            assert len(tips)==2
            ports.append((mid,p,tips))
        walk.extend((a,b,v))
    return walk,ports


def wall(side):
    base = cubic_wall(side)
    spines,graph = edge_regions(base)
    footprints = defaultdict(set)
    gates = {}
    phase_graph = nx.Graph()
    for (u,v),chain in spines.items():
        walk,ports = native_spine(graph,chain)
        for (i,j),(mid,p,tips) in zip(product(range(3),repeat=2),ports):
            position = walk.index(mid)
            for phase,route in (((u,i),walk[:position+1]),((v,j),walk[position:])):
                footprints[phase].update(route)
                footprints[phase].update((p,*tips))
            phase_graph.add_edge((u,i),(v,j))
            for bit,t in enumerate(tips):
                assert t not in gates
                gates[t] = ((u,i),(v,j),bit)
    occupancy = Counter(v for region in footprints.values() for v in region)
    depth = nx.single_source_shortest_path_length(graph,0)
    spans = {}
    for phase,region in footprints.items():
        assert nx.is_connected(graph.subgraph(region))
        assert max(nx.single_source_shortest_path_length(graph.subgraph(region),phase[0]).values())<=17
        spans[phase] = min(depth[v] for v in region),max(depth[v] for v in region)
    assert max(occupancy.values())<=6 and all(occupancy[v]==2 for v in gates)
    assert not nx.is_planar(phase_graph) and phase_graph.number_of_edges()==9*base.number_of_edges()
    assert all(phase_graph.has_edge((u,0),(v,0)) for u,v in base.edges())
    n,e = len(graph),base.number_of_edges()
    active = len(gates)
    target = e+e//2
    assert active==18*e
    thick,z,offset = tune_additive_cutoff(graph,list(graph),active,0,target)
    r = 2*n+31
    pivots = (7*r+6)*n//2
    limit = Fraction(45*pivots,16)
    opt_yes,opt_no = r*(offset+2*e),r*(offset+4*e)
    assert opt_yes<limit<=opt_no
    # Compute the exact omitted price on these geometry-level signed gates.
    # All nonconstant mixed tables have range 2R and all ordinary tables have range zero.
    intervals = Counter((min(spans[a][0],spans[b][0]),max(spans[a][1],spans[b][1]))
                        for a,b,_ in gates.values())
    longest = max(b-a+1 for a,b in intervals)
    assert longest<=69
    budgets = []
    for period in (13,37,83,5000):
        best = min(sum(2*r*count for (a,b),count in intervals.items() if a+(h-a)%period<=b)
                   for h in range(min(period,max(depth.values())+2)))
        average = sum(Fraction(2*r*count*min(period,b-a+1),period) for (a,b),count in intervals.items())
        assert best<=average
        if period==5000:
            assert opt_yes+average<limit
        budgets.append((period,best//r))
    print("wall side, old/physical/phase sites, gates, max congestion/span, treewidth lower, "
          "registered optima and threshold, omitted costs in R",side,len(base),n,len(footprints),active,
          max(occupancy.values()),longest,side-1,opt_yes,limit,opt_no,budgets,flush=True)


if __name__=="__main__":
    for side in (2,3,5):
        wall(side)
