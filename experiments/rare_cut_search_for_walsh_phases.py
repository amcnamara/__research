"""Find a maximum cut when at most the supplied number of edges miss it."""

from itertools import product

import networkx as nx


def joined_edges(neighbors):
    return tuple((u,v) for u,row in enumerate(neighbors) for v in sorted(row) if u < v)


def compress_cut(n, edges, sides, wrong, limit):
    """Find a cut of this prefix missing at most limit, given one missing limit+1."""
    terminals = sorted({v for edge in wrong for v in edge})
    first,*others = terminals
    crossing = nx.Graph()
    crossing.add_nodes_from(range(n))
    crossing.add_edges_from((u,v,{"capacity":1}) for u,v in edges if (u,v) not in wrong)
    source,sink = n,n+1
    crossing.add_nodes_from((source,sink))
    infinity = len(edges)+1
    for bits in product((0,1),repeat=len(others)):
        flip = {first:0,**dict(zip(others,bits))}
        missed = sum(flip[u] == flip[v] for u,v in wrong)
        if missed > limit:
            continue
        network = crossing.copy()
        for u,side in flip.items():
            network.add_edge(sink if side else source,u,capacity=infinity)
        cost,(_,on_one) = nx.minimum_cut(network,source,sink)
        if cost+missed <= limit:
            return tuple(side ^ (u in on_one) for u,side in enumerate(sides))
    return None


def cut_with_budget(n, edges, limit):
    """Incrementally maintain a cut, or certify that even a prefix exceeds the budget."""
    if n-1 <= 2*limit:
        for tail in product((0,1),repeat=n-1):
            sides = (0,*tail)
            if sum(sides[u] == sides[v] for u,v in edges) <= limit:
                return sides
        return None
    sides = (0,)*n
    wrong = set()
    for i,(u,v) in enumerate(edges):
        if sides[u] != sides[v]:
            continue
        wrong.add((u,v))
        if len(wrong) <= limit:
            continue
        prefix = edges[:i+1]
        sides = compress_cut(n,prefix,sides,wrong,limit)
        if sides is None:
            return None
        wrong = {(a,b) for a,b in prefix if sides[a] == sides[b]}
    return sides


def minimum_within(neighbors, limit):
    """Return the optimum and a minimizing coloring if the optimum is at most limit."""
    if limit < 0:
        return None
    n = len(neighbors)
    if not n:
        return 0,()
    edges = joined_edges(neighbors)
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(edges)
    try:
        colors = nx.bipartite.color(graph)
    except nx.NetworkXError:
        pass
    else:
        return 0,tuple(colors[u] ^ colors[0] for u in range(n))
    for guess in range(1,min(limit,len(edges))+1):
        sides = cut_with_budget(n,edges,guess)
        if sides is not None:
            return guess,tuple(bit ^ sides[0] for bit in sides)
    return None
