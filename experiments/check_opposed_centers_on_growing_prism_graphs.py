"""Recover all vertices, even isolates and degree-two primary bits, from conflicting pairs."""

from fractions import Fraction as F
from itertools import product
from random import Random

import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import AbsorbedShore,OpposedShore
from check_absorbing_incidence_weights_on_measured_prism_pairs import observed_layers,small
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore
from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedPrism,ThreeFillShore


def single(graph):
    n=len(graph)
    if not n or set(graph)!=set(range(n)) or nx.number_of_selfloops(graph):
        raise ValueError("number vertices from zero and exclude loops")
    used=4*graph.number_of_edges()+2*len(list(nx.isolates(graph)))
    prism=nx.circular_ladder_graph(max(4,2*((used+5)//6)))
    color=nx.bipartite.color(prism)
    old=list(prism.edges())
    def active(e):
        return len(prism)+12*e+5*(1-color[old[e][0]])
    sockets,checks,taps=[],[],[]
    cursor=0
    for v in range(n):
        d=graph.degree(v)
        count=d or 2
        chain=list(map(active,range(cursor,cursor+count)))
        cursor+=count
        for a,b in zip(chain,chain[1:]):
            checks.append((a+2,b+3,int(bool(d))))
        taps.append((chain[0]+3,1))
        sockets.append([(a+4,1) for a in chain[1:]]+[(chain[-1]+2,0)] if d else [])
    for u,v in graph.edges():
        left,right=active(cursor),active(cursor+1)
        cursor+=2
        a,x=sockets[u].pop()
        b,y=sockets[v].pop()
        checks.extend(((a,left+5,x),(b,right+6,y),(left+6,right+5,1)))
    assert not any(sockets) and cursor==used
    assert len({v for a,b,c in checks for v in (a,b)})==2*len(checks)
    assert not {v for v,_ in taps}&{v for a,b,c in checks for v in (a,b)}
    return GuardedPrism(None,prism,tuple(checks),tuple(taps),used-2*graph.number_of_edges(),
                        len(old)-used,taps[0])


def inspect(g,index):
    job=single(g)
    l,(o,inactive),t=observed_layers(job)
    r=OpposedShore(l,o,t)
    try:
        OpposedShore(l,inactive,t)
    except EmptyShore:
        pass
    else:
        raise AssertionError("passive shore acquired a ground")
    m=g.number_of_edges()
    assert len(r.trace)==m and sorted(r.raw)==sorted(2**d for _,d in g.degree())
    assert r.constant==2**(m+len(list(nx.isolates(g))))*3**job.spare
    assert r.activity==(1,)*len(g)
    assert nx.is_isomorphic(r.graph,nx.Graph(g))
    count=sum(all(not (b[u] and b[v]) for u,v in g.edges()) for b in product((0,1),repeat=len(g)))
    assert r.constant*count==ThreeFillShore(l,o,t).count
    assert abs(r.mass(F(1,2**18))/(r.constant*count)-1)<F(1,1000)
    word=r.draw(F(1,2**18),Random(673+index))
    bits=[(word>>v&1)^x for v,x in job.taps]
    assert all(not(bits[u] and bits[v]) for u,v in g.edges())
    assert all((word&m).bit_count()%2==b for _,m,b in t)
    try:
        plain=AbsorbedShore(l,o,t)
    except ValueError as e:
        return str(e)
    return "fewer roots" if len(plain.roots)<len(g) else "same order"


def main():
    from collections import Counter
    passed=Counter()
    atlas=[g for g in nx.graph_atlas_g() if 1<=len(g)<=6]
    for i,g in enumerate(atlas):
        passed[inspect(g,i)]+=1
    print("all unlabeled simple graphs on one through six vertices",len(atlas),passed)
    assert len(atlas)==208
    # Subdividing every edge of K4 eliminates those degree-two primaries under ordinary
    # low-degree contraction. Their incident hard-core constraints become full interactions.
    graph=nx.Graph()
    for i,(u,v) in enumerate(nx.complete_graph(4).edges()):
        graph.add_edges_from(((u,i+4),(i+4,v)))
    result=inspect(graph,834)
    print("subdivided K4, old response",result)
    assert result=="a full pair has nonzero determinant"
    l,shores,t=observed_layers(small(False))
    for i,o in enumerate(shores):
        r=OpposedShore(l,o,t)
        assert r.activity==(1,)*4 and r.constant==64
        assert r.graph.number_of_edges()==(6,2)[i]
        assert abs(r.mass(F(1,2**18))-(320,576)[i])<F(1,1000)


if __name__=="__main__":
    main()
