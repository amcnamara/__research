"""Independent ordered-flow counts on the two controls and the induced six-cycle test."""
from itertools import product
import networkx as nx
from cographic_local_normals import expand_vertex
from tripartite_prism_groups_on_a_cubic_torus import build,signs
from collections import Counter
def controls():
    a=nx.cycle_graph(10)
    a.add_edges_from((i,i+5) for i in range(5))
    for g in (a,nx.petersen_graph()):
        yield expand_vertex(10,sorted(g.edges()),0)
def rows(v,e):
    m=len(e)
    tri=[tuple(t+j for j,a in enumerate(e,1) if x in a) for x in range(v) for t in (0,m)]
    n,f=build(2*m,[c for r in tri for c in signs(r,0)])
    return n,f+tuple((a,a+m) for a in range(1,m+1))
def census(v,e):
    g=nx.Graph(e)
    m=len(e)
    basis=[sum(1<<e.index((x,y) if (x,y) in e else (y,x)) for x,y in zip(p,p[1:]+p[:1])) for p in nx.cycle_basis(g)]
    U=[0]
    for z in basis: U += [x^z for x in U]
    assert len(set(U))==1<<(m-v+1)
    M=[u for u in U if u.bit_count()==v]
    counts=Counter(sum((u|w)==(1<<m)-1 for w in U) for u in M)
    n,f=rows(v,e)
    total=sum(k*i for k,i in counts.items())
    print("primaries, signed rows, flows, spanning, completion histogram, total",
          n,len(f),len(U),len(M),dict(sorted(counts.items())),total,flush=True)
    assert (n,len(f),len(U))==(904,2940,128)
    return len(M),counts,total

from random import Random
from simultaneous_six_cycle_corrections_for_the_coupled_prism_marker import (
    extend,pentagons,recover,rotor,switches,valid)


def positive(side):
    g=rotor(side)
    order=list(g)
    Random(81213+side).shuffle(order)
    g=nx.relabel_nodes(g,dict(enumerate(order)))
    f,ops=switches(g)
    m=side*side
    assert nx.node_connectivity(nx.grid_2d_graph(side,side,periodic=True))==4 if side<=8 else True
    assert len(list(pentagons(g)))==m and len(ops)*2==m
    assert nx.number_connected_components(f)==m+1 and extend(g,f) is None
    # The external matching leaves one odd component per grid site.
    assert sorted(map(len,nx.connected_components(f)))==[5]*m+[m]
    for delete,insert in ops:
        assert all(f.has_edge(*e) for e in delete)
        assert all(g.has_edge(*e) and not f.has_edge(*e) for e in insert)
        f.remove_edges_from(delete)
        f.add_edges_from(insert)
    assert nx.is_connected(f) and valid(g,recover(g))
    print("side, vertices, circuits switched, component length",side,len(g),len(ops),len(f))


if __name__=="__main__":
    a,b=controls()
    assert census(*a)==(13,{2:8,4:5},36)
    assert census(*b)==(8,{0:8},0)
    for v,e in (a,b):
        assert recover(nx.Graph(e)) is None
    for s in (4,6,8,12,22):
        positive(s)
