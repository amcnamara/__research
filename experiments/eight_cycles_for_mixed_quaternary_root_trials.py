"""Recover the protected return certificates from eight cycles sharing a surviving component."""

from itertools import combinations

import networkx as nx


def cycle_edges(cycle):
    if len(cycle)<3 or len(cycle)!=len(set(cycle)):
        raise ValueError("expected a simple cycle")
    return [(cycle[i-1],v) for i,v in enumerate(cycle)]


def one_theta(graph):
    """Find an actual edge with two internally disjoint alternative paths."""
    for u,v in list(graph.edges):
        graph.remove_edge(u,v)
        try:
            paths = list(nx.node_disjoint_paths(graph,u,v,cutoff=2))
        except nx.NetworkXNoPath:
            paths = []
        finally:
            graph.add_edge(u,v)
        if len(paths)==2:
            return ((u,v),*map(tuple,paths))
    raise AssertionError("the island union contains no chorded cycle")


def return_pair(graph,cycles):
    """Use a supplied eight-cycle model. Return two thetas, two removable cycles, or one of each."""
    if graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph):
        raise ValueError("expected a simple undirected graph")
    if not nx.is_biconnected(graph) or min(d for _,d in graph.degree)<3:
        raise ValueError("the model needs a 2-connected region of minimum degree three")
    cycles = tuple(map(tuple,cycles))
    if len(cycles)!=8 or sum(map(len,cycles))!=len(set().union(*cycles)):
        raise ValueError("eight disjoint cycles are required")
    outside = graph.copy()
    for cycle in cycles:
        for u,v in cycle_edges(cycle):
            outside.remove_edge(u,v)
    components = list(nx.connected_components(outside))
    labels = [frozenset(i for i,cycle in enumerate(cycles) if not piece.isdisjoint(cycle))
              for piece in components]
    try:
        main = next(i for i,s in enumerate(labels) if len(s)==8)
    except StopIteration as error:
        raise ValueError("one surviving component must meet every cycle") from error
    islands = {s:outside.subgraph(c).copy() for i,(c,s) in enumerate(zip(components,labels))
               if i!=main and len(s)<=2}
    single = [i for i in range(8) if frozenset((i,)) in islands]

    def single_theta(i):
        region = islands[frozenset((i,))].copy()
        region.add_edges_from(cycle_edges(cycles[i]))
        return one_theta(region)

    if len(single)>=2:
        return "two thetas",single_theta(single[0]),single_theta(single[1])
    if single:
        j = next(i for i in range(8) if i!=single[0])
        return "hybrid",single_theta(single[0]),cycles[j]
    for i,j in combinations(range(8),2):
        if frozenset((i,j)) not in islands:
            return "two cycles",cycles[i],cycles[j]

    def connector(i,j):
        island = islands[frozenset((i,j))]
        starts = set(cycles[i]) & island.nodes
        ends = set(cycles[j]) & island.nodes
        length,paths = nx.multi_source_dijkstra(island,starts,weight=None)
        return paths[min(ends,key=length.__getitem__)]

    def clique_theta(a,b,c,d):
        region = islands[frozenset((a,b))].copy()
        for i in (a,b):
            region.add_edges_from(cycle_edges(cycles[i]))
        for i in (c,d):
            first,second = connector(a,i),connector(i,b)
            ring = nx.Graph(cycle_edges(cycles[i]))
            middle = nx.shortest_path(ring,first[-1],second[0])
            path = first+middle[1:]+second[1:]
            region.add_edges_from(zip(path,path[1:]))
        return one_theta(region)

    return "paired islands",clique_theta(0,1,2,3),clique_theta(4,5,6,7)
