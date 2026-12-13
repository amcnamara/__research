"""Swap individual source tokens in a public numbered two-shore layout."""

from dataclasses import replace

import networkx as nx

from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import calibration, marker, two_layers


class Wiring:
    def __init__(self, front, back, switches, **kwargs):
        """One switch lists pairs ((a,b),(c,d)) of edges with exchangeable b,d endpoints.
        The two incident service slots do not move. No edge belongs to two switches.
        """
        self.base = two_layers(front,back,**kwargs)
        # Mirror links, then the first layer's chain links, then two records per edge.
        start = 2*self.base.sources-len(front)
        positions = {}
        for j,(u,v) in enumerate(front.edges):
            positions[u,v] = start+2*j+1
            positions[v,u] = start+2*j
        edges = {frozenset(e) for e in front.edges}
        assigned = set()
        self.swaps = []
        for group in switches:
            moves = []
            for (a,b),(c,d) in group:
                if len({a,b,c,d}) != 4:
                    raise ValueError("four distinct endpoints required")
                for e in [(a,b),(c,d)]:
                    if frozenset(e) in assigned:
                        raise ValueError("overlapping service switch")
                    assigned.add(frozenset(e))
                for e in [(a,d),(c,b)]:
                    if frozenset(e) in edges:
                        raise ValueError("crossed edge collision")
                    edges.add(frozenset(e))
                moves.append((positions[a,b],positions[c,d]))
            if not moves:
                raise ValueError("empty switch")
            self.swaps.append(tuple(moves))

    def packet(self, bits):
        checks = list(self.base.checks)
        for moves,b in zip(self.swaps,bits,strict=True):
            if b not in (0,1):
                raise ValueError("binary seam")
            if b:
                for p,q in moves:
                    a,u,x = checks[p]
                    c,v,y = checks[q]
                    checks[p] = c,u,y
                    checks[q] = a,v,x
        return replace(self.base,checks=tuple(checks))


def triangle_control():
    g,root = marker(1,1)
    g.add_edges_from((6+a,6+b) for a,b in nx.circular_ladder_graph(3).edges)
    g.add_edge(root,6)
    h = calibration(8,1)
    changes = [[((6+i,7+i),(9+i,10+i))] for i in range(2)]
    return Wiring(g,h,changes), g,h,changes


def zero_targets(rows0,rows1):
    """One common exterior complement on the union of all prospective measurements."""
    adjacency = nx.Graph()
    for row in (rows0,rows1):
        for (a,b),d in row:
            if adjacency.has_edge(a,b) and adjacency[a][b]['rhs']!=d:
                raise ValueError("clashing fixed observations")
            adjacency.add_edge(a,b,rhs=d)
    potential = {}
    for u in adjacency:
        if u in potential:
            continue
        potential[u] = 0
        for a,b in nx.bfs_edges(adjacency,u):
            potential[b] = potential[a]^adjacency[a][b]['rhs']
    if any(potential[a]^potential[b]!=e['rhs'] for a,b,e in adjacency.edges(data=True)):
        raise ValueError("a cycle has inconsistent parity")
    return {v for v,b in potential.items() if b}
