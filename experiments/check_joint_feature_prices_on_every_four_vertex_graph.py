"""Verify the binary feature wiring and shore prices for every four-vertex graph, including isolates."""

from itertools import combinations, product
from math import prod

import networkx as nx

from conditioned_cyclic_planar_sat_spin_words import edge_options
from independent_sets_in_binary_measured_planar_sat_prisms import compile_independent_sets


def feature_values(job, x):
    """Complete the actually compiled signed paths from only their printed checks and declared decode taps."""
    graph = nx.Graph()
    graph.add_nodes_from(range(len(job.features)))
    seed = {}
    for sites, rhs in job.checks:
        if len(sites) == 1:
            seed[sites[0]] = rhs
        else:
            graph.add_edge(*sites, sign=rhs)
    for vertex,(i,offset) in enumerate(job.decoding):
        seed[i] = ((x >> vertex) & 1) ^ offset
    values = dict(seed)
    for start in seed:
        for u,v in nx.bfs_edges(graph,start):
            value = values[u]^graph[u][v]["sign"]
            assert values.setdefault(v,value) == value
    assert len(values) == len(job.features)
    assert all(sum(values[i] for i in sites)%2 == rhs for sites,rhs in job.checks)
    return values


def two_shores(job, x):
    n = len(job.prism)
    blocks = [[] for _ in job.prism.edges()]
    for i,pair in enumerate(job.features):
        edge,offset = divmod(pair[0]-n,12)
        blocks[edge].append((i,(offset,(pair[1]-n)%12)))
    values = feature_values(job,x)
    colors = nx.bipartite.color(job.prism)
    totals = []
    for flip in (0,1):
        cost, ways = -n//2, 1
        for (u,v),block in zip(job.prism.edges(),blocks,strict=True):
            marker = [0]*12
            sector = 0
            for j,(site,(p,q)) in enumerate(block):
                marker[p] = marker[q] = 1 << j
                sector |= values[site] << j
            table,_ = edge_options(0,colors[u]^flip,colors[v]^flip,tuple(marker))
            energy,mult = table[sector]
            cost += energy
            ways *= mult
        totals.append((cost,ways))
    return totals


def all_graphs():
    n = 4
    possible = list(combinations(range(n),2))
    trials = 0
    for bits,copies in product(range(1 << len(possible)), (0,1,2)):
        graph = nx.empty_graph(n)
        graph.add_edges_from(edge for i,edge in enumerate(possible) if bits >> i & 1)
        m = graph.number_of_edges()
        job = compile_independent_sets(graph,copies)
        base = -len(job.prism)//2 - 5*job.prism.number_of_edges() + m+1
        for x in range(1 << n):
            hits = sum((x >> u) & (x >> v) & 1 for u,v in graph.edges())
            correct, opposite = two_shores(job,x)
            assert correct[0] == base+hits and opposite[0] == base+1
            activity = 1 << (copies*x.bit_count())
            assert correct[1] == job.ground_factor*activity*3**hits//2**hits
            opposite_arc = prod(12 if x >> u & 1 else 4 for u,v in sorted(graph.edges()))
            assert opposite[1] == 6*opposite_arc*2**job.isolated*3**job.spare*activity
            trials += 1
    print("four-vertex graphs, activities, feature sectors checked at both shores",64,3,trials)


if __name__ == "__main__":
    all_graphs()
