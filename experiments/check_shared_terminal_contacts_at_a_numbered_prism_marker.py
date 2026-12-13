"""Shared versus distinct last flags. The optional physical replay starts at
the recognized numbered frame. The full lower uses compact subtree weights.
"""

from fractions import Fraction as F
from random import Random
from sys import argv
from types import SimpleNamespace

import networkx as nx
import numpy as np

from check_arm_layers_and_root_comparisons_on_weighted_prism_graphs import count
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_two_route_marker_odds_without_counting_prism_completions import flags,issue
from distinct_terminal_degrees_in_the_numbered_prism_marker import (
    LIMIT,Mixed,acquired,lower_comparison,totals,
)
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import estimate_received
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from two_arms_before_an_unrestricted_prism_bank import (
    contacts,cross,dimensions,ratio_counts,shift,
)
from two_route_marker_odds_without_counting_prism_completions import estimate


def motifs():
    # Six links from 0 to 9, then two immediate parents and two terminals.
    base = [(0,1),(1,2),(2,3),(3,1),(0,4)]+[(j,j+1) for j in range(4,9)]
    base += [(9,10),(9,11)]
    tails = [(u,v) for u in (12,13) for v in range(20,28)]
    shared = base+[(10,12),(10,13),(11,12)]+tails
    separate = base+[(10,12),(11,13)]+tails+[(12,28)]
    for mode,extra,ten in (
            ("shared",shared+[()],1),
            ("discount",shared+[(11,)],1),
            ("single",separate+[(27,28)],1),
            ("two",separate+[(13,28)],2)):
        assert len(extra)==32
        g = nx.Graph(r for r in extra if len(r)==2)
        assert sorted(d for _,d in g.degree if d>=9)==[9 if ten==1 else 10,10]
        assert nx.shortest_path_length(g,0,12)==nx.shortest_path_length(g,0,13)==8
        # An isolated temporary leaf realizes the unary inactive multiplicity.
        if mode=="discount":
            g.add_edge(11,99)
        m = count(g,[0,1])
        z = count(g)
        t = flags(extra)
        yield mode,t,ten,tuple((3 if mode=="shared" else 1)*k for k in (z-m,m))


def verify(rec,ten,z):
    seen,bound,coin = acquired(rec)
    assert len(seen)==ten and bound.cells==32 and bound.kind=="00"
    p = F(z[int(not rec.inverted)],sum(z))
    assert abs(coin.probability()-p)<coin.error<F(1,4)
    _,old = estimate(rec)
    assert abs(old.probability()-p)<=old.error
    try:
        estimate_received(rec)
    except ValueError as e:
        assert "more than five" in str(e)
    else:
        raise AssertionError("old fixed-depth coin accepted the terminal cap")
    try:
        direct = RoutedLatin(rec.triples,rec.marker).counts()
    except ValueError as e:
        assert "pendant" in str(e)
        direct = None
    assert direct in (None,z)
    print("names,counts,rate,prior,draw,error,prunable",sorted(seen),z,p,
          float(old.probability()),float(coin.probability()),float(coin.error),
          direct is not None,flush=True)


def bundles():
    last = None
    for mode,t,ten,z in motifs():
        program = issue(t,0,{9*i+4*r for i in range(32) for r in range(3)})
        job,reader,obs,tap = carrier(program)
        rec = ReceivedJoin(reader,{},obs,tap)
        assert rec.program==program and rec.inverted and rec.unit==job.ground_factor
        fixed = program.default,tap
        if last is not None:
            assert fixed==last
        last = fixed
        print("bundles",mode,rec.law.N,len(obs),tap,flush=True)
        verify(rec,ten,z)
        f = RotationFactors(rec.triples,rec.marker)
        root = f.tables[f.at][0][0]
        rng = Random(820991)
        for use in (False,True):
            picked = [e for ids,tbl in f.tables for e in
                      tbl[tuple(int(use and a==root) for a in ids)][0]]
            w = rec.lift(picked,rng)
            n = rec.law.N
            bits = np.frombuffer(w.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
            names = 1^np.unpackbits(bits,bitorder="little")[:30*n]
            assert all(names[a-1]^names[b-1]==c for (a,b),c in obs)
            value = tuple(int(names[v-1]) for v in tap)
            assert value[0]^value[1]==use
            spins = names.reshape(n,30).sum(axis=1)%2
            word = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
            assert rec.law.energy(word)==rec.law.floor
            print("physical",value,"zero excess",flush=True)
        del rec,reader,job


def lower():
    for c in range(6):
        m = Mixed(c)
        g = nx.cycle_graph(4)
        graph = nx.Graph(contacts(g,2,2,1,unwired=(1,3),terminal=m))
        assert nx.is_bipartite(graph)
        assert sum(graph.degree(v)==10 for v in graph[(0,)] if v!=(1,))==5-c
        u,v = ratio_counts(7,2,4,2,2,1,terminal=m)
        assert count(graph,[(0,),(1,)])==u*u and count(graph)==u*(u+2*v)
    comp = lower_comparison()
    m = comp.terminal()
    assert 2*(5**8-m.ordinary)==LIMIT+1
    diff,_,den = cross(8,terminal=m)
    assert 500000000153*den < -2*diff*10**12 < 500000000154*den
    assert -diff*4*(1<<34)>den*((1<<34)+4)
    r,T,trials = comp.schedule(3,F(1,5),F(1,100))
    print("exceptions, gap, offset, subtree pairs",LIMIT+1,-2*diff/den,
          shift(8,terminal=m),totals.cache_info(),flush=True)
    print("band,r,T,trials",comp.band,r,T,trials)
    center = (18**r).bit_length()-1-3*r
    for j in (center-40,center+40):
        t = shift(8,terminal=m)+j
        u,v = ratio_counts(18,3,6,r,t,8,terminal=m)
        num,den = 2*v,u+2*v
        print("compact",t,dimensions(6,6,r,t,8,unwired=3,terminal=m),num/den)
        if j<center:
            a,b = num,den
        else:
            assert 10**12*(num*b-den*a)>500000000145*den*b


if __name__=="__main__":
    if argv[1:]==["bundles"]:
        bundles()
    else:
        for mode,t,ten,z in motifs():
            print("control",mode)
            verify(SimpleNamespace(triples=t,marker=0,law=SimpleNamespace(
                N=1,q=F(1,1<<1000)),inverted=True),ten,z)
        lower()
