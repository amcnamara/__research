"""Compile a two-outgoing-edge orientation to reciprocal Latin contacts.

The empty set is the common default in inverted mode. The distinguished
arc is the first cell and the marker is its silent rotation.
"""
from collections import defaultdict
from dataclasses import replace

import networkx as nx

from exchanged_latin_blocks_at_the_prism_marker import exchange,ordered_program,Split


def orientation(graph):
    """Assign an edge to one of two slots of its tail."""
    if graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph):
        raise ValueError("expected a simple graph")
    edges = list(graph.edges())
    cover = nx.Graph()
    cover.add_nodes_from(range(len(edges)))
    cover.add_edges_from((i,(v,b)) for i,e in enumerate(edges) for v in e for b in (0,1))
    chosen = nx.bipartite.maximum_matching(cover,top_nodes=range(len(edges)))
    if len(chosen)!=2*len(edges):
        raise ValueError("no orientation with at most two outgoing edges")
    out = nx.DiGraph()
    out.add_nodes_from(graph)
    for i,(u,v) in enumerate(edges):
        out.add_edge(*((u,v) if chosen[i][0]==u else (v,u)))
    return out


def contacts(digraph,marked):
    """Create two arcs per variable. Slots left over point at one forced zero."""
    if not digraph.is_directed() or nx.number_of_selfloops(digraph) or not digraph.has_edge(*marked):
        raise ValueError("expected a marked directed edge of a loop-free graph")
    if any(d>2 for _,d in digraph.out_degree):
        raise ValueError("out-degree over two")
    arcs = list(digraph.edges())
    arcs.remove(marked)
    arcs.insert(0,marked)
    dummy = object()
    for u,d in digraph.out_degree:
        arcs.extend([(u,dummy)]*(2-d))
    pad = len(arcs)>digraph.number_of_edges()
    if pad:
        arcs.extend([(dummy,dummy)]*2)
    out,into = defaultdict(list),defaultdict(list)
    for i,(u,v) in enumerate(arcs):
        out[u].append(i)
        if u!=v:
            into[v].append(i)
    wires = {}
    for v,(a,b) in out.items():
        interior = into[v]
        if v==dummy:
            interior = [b,*interior,a]
        points = [(a,2)]+[(i,0) for i in interior]
        ends = [(i,1) for i in interior]+[(b,2)]
        for x,y in zip(points,ends,strict=True):
            assert x[0]!=y[0] and x not in wires and y not in wires
            wires[x],wires[y] = y,x
    return wires,tuple(arcs)


def compile_contacts(digraph,marked,*,inverted=True):
    wires,arcs = contacts(digraph,marked)
    triples = exchange(wires,[(1,1,2)]*len(arcs))
    if inverted:
        # Every cell is silent at the default. Set the first slot as tap.
        default = {9*i+4*j for i in range(len(arcs)) for j in range(3)}
        g = ordered_program(triples,1,default)
        g = Split(g.rows,inverted=True,by_color=True)
    else:
        # The singleton at the marked source is active. The two nominations are
        # distinct and no other variable is active anywhere.
        default = set()
        for i,(x,y) in enumerate(arcs):
            shift = 2*int(x==marked[0])+int(y==marked[0])
            default.update(9*i+3*j+(j+shift)%3 for j in range(3))
        g = ordered_program(triples,0,default)
    assert g.rows[0][int(not inverted)]==1 and g.program.advances(3)
    assert g.lift(sum(1<<i for i in default))==g.program.default
    return triples,g


def close_perturbation():
    """One cell moves the tie from 01 to 02; same default and silent probe."""
    from exchanged_latin_blocks_at_the_prism_marker import parallel
    route = parallel()
    p = exchange(route,[(1,1,2)]*2)
    r = exchange(route,[(1,1,2),(1,2,1)])
    default = {9*i+4*j for j in range(3) for i in (0,1)}
    x = ordered_program(p,1,default)
    # Keep all unchanged labels in their slots. Assign replacements by color.
    to = {}
    for z in range(6):
        old = [i+1 for i,(a,b) in enumerate(zip(p,r)) if a!=b and a[2]==z]
        new = [i+1 for i,(a,b) in enumerate(zip(p,r)) if a!=b and b[2]==z]
        to.update(zip(old,new,strict=True))
    rows = x.rows[:12]+tuple(tuple(to.get(v,v) for v in row) for row in x.rows[12:])
    a = replace(x.program,inverted=True)
    b = Split(rows,inverted=True,by_color=True).program
    assert a.default==b.default and a.m==b.m==18
    return a,b
