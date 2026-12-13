"""Flip whole alternating circuits of unbounded length, recovered from unmarked edges."""

import networkx as nx

from simultaneous_six_cycle_corrections_for_the_coupled_prism_marker import (
    edge, extend, pentagons, recover, rotor, valid, walk)


def free_factors(g):
    """Return starting and corrected two-factors. None means unrecognized."""
    if (not g or g.is_multigraph() or g.is_directed() or nx.number_of_selfloops(g)
            or any(d!=3 for _,d in g.degree())):
        return None
    rims = list(pentagons(g))
    owner = {x:j for j,c in enumerate(rims) for x in c}
    if not rims or len(owner)!=5*len(rims):
        return None
    rest = set(g)-set(owner)
    hubs = g.subgraph(rest)
    if len(rest)!=len(rims) or any(d!=2 for _,d in hubs.degree()):
        return None
    f = nx.Graph(hubs)
    for c in rims:
        nx.add_cycle(f,c)
    result = f.copy()
    # Remove any one alternating matching on each hub. Add all spokes.
    for part in nx.connected_components(hubs):
        if len(part)%2:
            return None
        cycle = walk(hubs.subgraph(part))
        result.remove_edges_from(zip(cycle[::2],cycle[1::2]))
    tips = {}
    for u in rest:
        a, = (x for x in g[u] if x in owner)
        if owner[a] in tips:
            return None
        tips[owner[a]] = a
        result.add_edge(u,a)
    # Compatibility is independent of the preceding hub matching.
    choices = nx.Graph()
    choices.add_nodes_from(tips)
    for i,a in tips.items():
        for x in f[a]:
            y, = (v for v in g[x] if v not in f[x])
            j = owner.get(y)
            if j is not None and j!=i and y in f[tips[j]]:
                choices.add_edge(i,j,link={i:x,j:y})
    assert all(d<=2 for _,d in choices.degree())
    for component in nx.connected_components(choices):
        if len(component)%2:
            return None
        piece = choices.subgraph(component)
        ends = [j for j,d in piece.degree() if d==1]
        path = list(nx.dfs_preorder_nodes(piece,source=min(ends) if ends else min(piece)))
        for i,j in zip(path[::2],path[1::2]):
            link = choices[i][j]["link"]
            result.remove_edge(tips[i],link[i])
            result.remove_edge(tips[j],link[j])
            result.add_edge(link[i],link[j])
    return f,result


def corrected(g):
    p = free_factors(g)
    if p is None:
        return None
    t = extend(g,p[1])
    assert valid(g,t)
    return t


def scrambled(s,split=False):
    """Test-only hub order, by a stride coprime to s squared."""
    g = rotor(s)
    ring = [(s+1)*j%(s*s) for j in range(s*s)]
    g.remove_edges_from(list(g.subgraph(ring).edges))
    n = s*s//2 if split else s*s
    for j in range(0,s*s,n):
        nx.add_cycle(g,ring[j:j+n])
    return g


def check():
    from random import Random
    for s in (4,6,8,10,12,16,22):
        # Count the eligible links themselves, including the extra last-row links.
        g = rotor(s)
        m = s*s
        simple = {(i,j) for i in range(m) for j in g[i] if i<j
                  if any(g.has_edge(m+5*i+a,m+5*j+b) for a in (1,4) for b in (1,4))}
        assert len(simple)==m//2+s//2-1
        assert valid(g,recover(g)) and valid(g,corrected(g))
        for split in (False,True):
            g = scrambled(s,split)
            labels = list(g)
            Random(90509+s).shuffle(labels)
            g = nx.relabel_nodes(g,dict(enumerate(labels)))
            assert recover(g) is None
            p,q = free_factors(g)
            delta = nx.Graph(set(edge(*k) for k in p.edges)^set(edge(*k) for k in q.edges))
            lengths = [len(c) for c in nx.connected_components(delta)]
            assert sum(lengths)==3*m and min(lengths)>6
            assert valid(g,corrected(g))
            print("s, hubs, consecutive eligible in original order, new flip min/max, circuits",
                  s,1+int(split),len(simple),min(lengths),max(lengths),nx.number_connected_components(q))


if __name__=="__main__":
    check()
