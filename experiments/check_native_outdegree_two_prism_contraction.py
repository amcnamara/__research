"""Independent checks of two-slot graph synthesis and the marker's occupied/empty phases."""
from fractions import Fraction as Q
from dataclasses import replace
from types import SimpleNamespace

import networkx as nx

from independent_sets_on_paired_rotation_contacts import PairedRotations,assignments
from named_prism_samples_from_two_nominated_rotations import third_probability,capped_silent_probability
from charging_a_uniform_independent_set_count_to_one_silent_prism_rotation import high,radius
from outdegree_two_conflicts_on_reciprocal_prism_cells import (
    compile_contacts,contacts,exchange,ordered_program,orientation)
from reading_independent_set_laws_from_numbered_prism_measurements import UnitHardCore
from rotation_covers_for_exchanged_latin_prism_colors import RotationCover
from rotations_of_two_routed_colors_at_ranked_prism_joins import IndependentWeights,RoutedLatin


def emitted(graph,marked):
    wires,arcs = contacts(graph,marked)
    triples = exchange(wires,[(1,1,2)]*len(arcs))
    cell = PairedRotations(triples,0)
    old = {}
    for (u,v),(x,y) in zip(arcs,cell.arcs,strict=True):
        if u in graph:
            assert old.setdefault(u,x)==x
        if v in graph:
            assert old.setdefault(v,y)==y
    assert len(set(old.values()))==len(graph) and set(old.values())==set(cell.graph)
    assert set(map(frozenset,cell.graph.edges()))=={
        frozenset((old[u],old[v])) for u,v in graph.edges()}
    assert (old[marked[0]],old[marked[1]])==cell.arcs[cell.marker_cell]
    return triples,cell,old


def atlas():
    cases = rejected = lifts = 0
    for g in nx.graph_atlas_g():
        if not g.size():
            continue
        # A two-out orientation requires and, by Hall, suffices for this condition.
        dense = any(g.subgraph(v for v in g if mask>>v&1).size()>2*mask.bit_count()
                    for mask in range(1,1<<len(g)))
        try:
            d = orientation(g)
        except ValueError as e:
            assert dense and str(e)=="no orientation with at most two outgoing edges"
            rejected += 1
            continue
        assert not dense
        mark = next(iter(d.edges()))
        t,c,idx = emitted(d,mark)
        marked = 0
        words = set()
        for s in assignments(g):
            a = {idx[v] for v in s}
            assert c.marked(a)==int(s.isdisjoint(mark))
            marked += c.marked(a)
            w = c.lift(a)
            assert c.read(w)==a and w not in words
            words.add(w)
        cases += 1
        lifts += len(words)
        assert len(words)==sum(1 for _ in assignments(c.graph))
        for flip in (0,1):
            dummy = SimpleNamespace(triples=t,marker=0,inverted=flip,law=SimpleNamespace(q=Q(1,1<<100)),
                                    fiber=SimpleNamespace(logical_count=1))
            p = Q(marked,len(words))
            assert abs(third_probability(dummy)-(1-p if flip else p))<=Q(1,3)
            cap = max(g.degree(mark[0])-1,g.degree(mark[1])-1,1)
            coin = capped_silent_probability(dummy,cap)
            chosen = 1-coin if flip else coin
            assert abs(chosen-p)<=radius(cap)
            assert (p==high(cap))==(chosen==high(cap))
            assert (p==Q(1,3))==(chosen==Q(1,3))
    print("atlas, rejections, lifts",cases,rejected,lifts,flush=True)


def broad():
    # Replace each edge of a toroidal triangular lattice by its own vertex, directed
    # towards the two lattice points. High degrees, two low-degree incidences per source.
    for side in (4,8):
        size = side**2
        d = nx.DiGraph()
        for x in range(size):
            i,j = divmod(x,side)
            for e,(p,q) in enumerate(((1,0),(0,1),(1,1))):
                y = ((i+p)%side)*side+(j+q)%side
                d.add_edges_from(((size+3*x+e,x),(size+3*x+e,y)))
        mark = next(iter(d.edges()))
        t,c,_ = emitted(d,mark)
        assert nx.is_connected(c.graph) and max(dict(c.graph.degree()).values())==6
        assert nx.is_connected(nx.Graph(c.arcs))
        for f in [lambda: RotationCover(t,0),lambda:RoutedLatin(t,0),
                  lambda:IndependentWeights({v:(1,1) for v in c.graph},c.graph.edges()),
                  lambda:UnitHardCore(c.graph,[1]*len(c.graph))]:
            try:
                f()
            except ValueError as e:
                print(side,str(e))
            else:
                raise AssertionError("the control should require a broader scope")
        print("subdivision",side,len(c.cells),len(c.graph),"recovered")


def marker_control():
    d = nx.DiGraph([(0,1)]+[(i,j) for i in range(2,6) for j in (0,1)])
    for inverted in [True,False]:
        t,s = compile_contacts(d,(0,1),inverted=inverted)
        a = PairedRotations(t,0)
        got = [0,0]
        for k in assignments(a.graph):
            w = sum(1<<i for i in a.lift(k))
            v = s.lift(w)
            assert s.decode(v)==w
            assert (v>>(s.program.marker-1)&1)==a.marked(k)
            got[a.marked(k)^int(inverted)] += 1
        assert got==([16,2] if inverted else [2,16])
        print("same applications of one silent probe, inverted, XOR sectors",inverted,got)


def forced():
    """Supervisor's loop control. A live star center has a contact to a forced zero."""
    g = nx.DiGraph([(1,0),(2,0),(3,0)])
    w,arcs = contacts(g,(1,0))
    assert len(arcs)==10 and arcs[4][0]==0 and arcs[4][1] not in g
    def key(slot):
        u,v = slot
        return ({0:4,4:0}.get(u,u),v)
    rows = exchange({key(a):key(b) for a,b in w.items()},[(1,1,2)]*10)
    c = PairedRotations(rows,0)
    u,v = c.arcs[c.marker_cell]
    assert u not in c.loops and v in c.loops
    assert (Q(8,9)-Q(17,30))==Q(29,90)>Q(1,4)
    for sign in (True,False):
        active = set() if sign else {u}
        g = ordered_program(rows,int(sign),set(c.lift(active)))
        p = replace(g.program,inverted=sign)
        dummy = SimpleNamespace(triples=rows,marker=0,inverted=sign,law=SimpleNamespace(q=Q(1,1<<100)),
                                fiber=SimpleNamespace(logical_count=1))
        expected = Q(1 if sign else 8,9)
        assert capped_silent_probability(dummy,3)==expected
        weights = [0,0]
        for s in assignments(c.graph):
            old = sum(1<<t for t in c.lift(s))
            word = g.lift(old)
            assert g.decode(word)==old and (word>>(p.marker-1)&1)==c.marked(s)
            weights[c.marked(s)] += 1
        assert weights==[1,8]
        print("forced-zero endpoint, inversion, edge counts, XOR coin",sign,weights,expected)
    # Repoint the tap at a double-forced cell without changing the logical table.
    i = next(i for i,(a,b) in enumerate(c.arcs) if a in c.loops and b in c.loops)
    dummy.marker = 9*i
    assert capped_silent_probability(dummy,3)==1


if __name__=="__main__":
    forced()
    marker_control()
    broad()
    atlas()
