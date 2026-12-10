"""Name a Hall witness on subgraphs of a public positive rank-one-deficit root."""

import networkx as nx

from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from naming_hall_cuts_with_one_unmatched_pair import CutProgram, installed_nonreach, opposite_marks


def rooted_cut(n, root, pairs):
    """Compile raw permissions on the submask face. Return the program and free SCCs."""
    pairs = tuple(pairs)
    if (n < 2 or not 0 <= root < 1 << (n*n) or len(pairs) != n-1
            or len({i for i,_ in pairs}) != n-1 or len({j for _,j in pairs}) != n-1
            or any(not (0 <= i < n and 0 <= j < n) or root >> (n*i+j) & 1 for i,j in pairs)):
        raise ValueError("expected a public root and n-1 installed disjoint missing edges")
    start, stop = n-1, n
    row = {i:k for k,(i,j) in enumerate(pairs)}
    col = {j:k for k,(i,j) in enumerate(pairs)}
    arcs = nx.DiGraph()
    arcs.add_nodes_from(range(n+1))
    for i in range(n):
        for j in range(n):
            if not root >> (n*i+j) & 1:
                arcs.add_edge(row.get(i,start),col.get(j,stop))
    on = nx.descendants(arcs,start)
    if stop in on:
        raise ValueError("the public root already has a perfect missing matching")
    off = nx.ancestors(arcs,stop)
    free = set(range(n-1))-on-off
    components = sorted(tuple(sorted(group)) for group in nx.strongly_connected_components(arcs.subgraph(free)))

    cells = tuple(e for e in range(n*n) if root >> e & 1)
    c = GateList(len(cells))
    optional = {e:i for i,e in enumerate(cells)}
    raw = [optional.get(e,c.zero) for e in range(n*n)]
    decision, unseen = installed_nonreach(c,n,pairs,raw)
    representative_marks = [unseen[group[0]] for group in components]
    complements = opposite_marks(c,representative_marks,len(components)+1) if components else []
    rails = {k:(decision,c.zero) for k in on}
    rails.update({k:(c.zero,decision) for k in off})
    for group, no, yes in zip(components,representative_marks,complements,strict=True):
        active = c.both(decision,yes), c.both(decision,no)
        rails.update((k,active) for k in group)
    vertices = [(decision,c.zero)]*(2*n)
    for k,(i,j) in enumerate(pairs):
        vertices[i] = rails[k]
        vertices[n+j] = rails[k][::-1]
    return CutProgram(c,cells,decision,tuple(vertices)), tuple(components)
