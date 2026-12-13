"""Collision and polar tests with the same two binary flows and recovered pairings."""

from collections import Counter
from random import Random

import networkx as nx

from classical_selector_comparisons_on_coupled_flows import SelectorSystem
from coupled_flows_from_the_numbered_prism_marker import CoupledGuard
from semilinear_shift_grouping import independent,solver


def edge(pair):
    return tuple(sorted(pair))


def octagons(g):
    """A cheap positive control in a known colorable family. No prescribed matching."""
    uses = Counter()
    cycles = []
    for ns in nx.simple_cycles(g,length_bound=8):
        if len(ns)!=8:
            raise ValueError("short cycle")
        c = {edge(t) for t in zip(ns,ns[1:]+ns[:1])}
        cycles.append(c)
        uses.update(c)
    match = {e for e in uses if uses[e]==4}
    cover = set(g)
    if Counter(x for e in match for x in e)!=Counter(cover):
        raise ValueError("no matching")
    for c in cycles:
        new = match^c
        if Counter(x for e in new for x in e)!=Counter(cover):
            continue
        h = g.copy()
        h.remove_edges_from(new)
        if not nx.is_bipartite(h):
            continue
        colors = dict.fromkeys(new,1)
        for ring in nx.cycle_basis(h):
            for j,e in enumerate(zip(ring,ring[1:]+ring[:1])):
                colors[edge(e)] = 2+(j%2)
        if all({colors[edge((x,y))] for y in g[x]}=={1,2,3} for x in g):
            return colors
    raise ValueError("no alternating return")


def collision_loss(g,planes,pins):
    """Inspect all normal collisions on a subspace of the free selector directions."""
    d = max(x.bit_length() for row in planes for x in row)
    _,kernel = solver([sum(((p>>j)&1)<<i for i,p in enumerate(pins)) for j in range(d)])
    k = d-len(kernel)
    seen = {0:(0,None)}
    witness = []
    bad = set()
    for e,row in zip(sorted(map(edge,g.edges)),planes,strict=True):
        for a in row:
            image = sum(((a&x).bit_count()%2)<<j for j,x in enumerate(kernel))
            if image not in seen:
                seen[image] = a,e
                continue
            b,h = seen[image]
            bad.add(e)
            group = {e}
            if h is not None:
                bad.add(h)
                group.add(h)
            witness.append((a^b,group))
    basis,remove = [],set()
    for a,group in witness:
        if len(independent(basis+[a]))>len(basis):
            basis.append(a)
            remove.update(group)
    assert len(remove)<=2*len(basis)<=2*k
    if remove:
        light,_ = low_cuts(g,remove)
        assert bad<=remove|light and len(bad)<50*k
    else:
        assert not bad
    cap = max(d-k,3*(d-k)-3)
    if 98*k<len(g)-2:
        assert 3*(len(planes)-len(bad))>cap
    return len(bad)


def low_cuts(g,remove):
    h = g.copy()
    h.remove_edges_from(remove)
    nx.set_edge_attributes(h,1,"capacity")
    tree = nx.gomory_hu_tree(h)
    light = set()
    cheap = [(x,y) for x,y,c in tree.edges(data="weight") if c<=2]
    for x,y in cheap:
        v = tree[x][y]["weight"]
        tree.remove_edge(x,y)
        a = nx.node_connected_component(tree,x)
        shore = {edge((s,t)) for s in a for t in h[s] if t not in a}
        assert len(shore)==v
        light.update(shore)
        tree.add_edge(x,y,weight=v)
    tree.remove_edges_from(cheap)
    ids = {x:j for j,part in enumerate(nx.connected_components(tree)) for x in part}
    marks = {ids[x] for e in remove for x in e}
    t = nx.Graph()
    t.add_nodes_from(ids.values())
    t.add_edges_from((ids[x],ids[y]) for x,y in cheap)
    assert nx.is_tree(t)
    assert {x for x in t if len(t[x])<2}<=marks
    thin = t.subgraph(x for x in t if len(t[x])==2 and x not in marks)
    assert all(len(c)<=2 for c in nx.connected_components(thin))
    assert len(light)<=2*len(cheap)<12*len(marks)
    return light,marks

def order(reader,s):
    triples = {frozenset(c):p for c,p in zip(reader.binary,s.planes,strict=True)}
    return [triples[frozenset(pair)] for pair in reader.selectors]


def pins(compile_graph):
    g = nx.petersen_graph()
    n,f = compile_graph(len(g),sorted(g.edges()))
    reader = CoupledGuard.from_clauses(f)
    s = SelectorSystem(reader)
    assert s.network.width==0 and s.network.ranks==(15,) and not s.count
    assert s.dimension==12
    planes = order(reader,s)
    g = reader.graph
    # All single linear pins. The affine constant has no effect on directions.
    freq = Counter(collision_loss(g,planes,[p]) for p in range(1,1<<12))
    rng = Random(7126)
    flat = [x for p in planes for x in p]
    for k in range(2,10):
        for j in range(25):
            collision_loss(g,planes,[rng.choice(flat)^rng.choice(flat) for _ in range(k)])
    print("Petersen, single-pin changed edges, mixed pin batches",sorted(freq.items()),200)


def growing(compile_graph):
    rng = Random(12614)
    for k in (8,10,12):
        n = k*k-1
        raw = nx.Graph()
        for i in range(n):
            raw.add_edges_from(((i,(i+1)%n),(n+i,n+(i+k)%n),(i,n+i)))
        v,m = len(raw),raw.number_of_edges()
        a,f = compile_graph(v,sorted(raw.edges()))
        rename = [0]+rng.sample(range(1,a+1),a)
        f = [tuple((1 if t>0 else -1)*rename[abs(t)] for t in c) for c in f]
        rng.shuffle(f)
        reader = CoupledGuard.from_clauses(f)
        assert (reader.n,len(f))==(75*v+4,489*v//2+6)
        g = reader.graph
        colors = octagons(g)
        assert len(reader.lift([colors[e] for e in reader.edges],reader.unit-1))==a
        s = SelectorSystem(reader)
        assert s.density()==(3*m,v+2,3*v+3)
        planes = order(reader,s)
        checks = []
        for j in range(1,6):
            points = rng.sample(planes,2*j)
            checks.append(collision_loss(g,planes,[x[0]^y[0] for x,y in
                                                   zip(points[::2],points[1::2])]))
        print("step, vertices, clauses, density, collided edges",k,v,len(f),s.density(),checks,flush=True)
