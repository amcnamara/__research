"""Harness for one full-weight seven-contact root on received bundles."""
from fractions import Fraction as F
from random import Random
from sys import argv
from types import SimpleNamespace

import networkx as nx
import numpy as np

from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_arm_layers_and_root_comparisons_on_weighted_prism_graphs import count
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_two_route_marker_odds_without_counting_prism_completions import flags,issue
from check_unbounded_degrees_behind_a_discounted_prism_flag import exact
from five_steps_between_seven_contact_prism_flags import estimate as spaced
from one_unattenuated_seven_at_the_measured_prism_edge import (
    ReceivedJoin,RotationFactors,marker_bounds,active_graph,estimate,eligible,
)
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from stop_at_one_discount_on_the_measured_prism_flag_graph import estimate as stopped


def program(cells,inv):
    default = set()
    x = cells[0][0]
    for i,e in enumerate(cells):
        s = 0 if inv or x not in e else e.index(x)+1
        default.update(9*i+3*j+(j+s)%3 for j in range(3))
    return issue(flags(cells),0,default)


def example(inv,length=0,extra=0):
    g = nx.Graph([(0,1),(8,9)])
    g.add_edges_from((u,v) for u in (0,1,8,9) for v in range(2,8)
                     if (u,v)!=(1,7))
    nx.add_cycle(g,range(10,15))
    g.add_edges_from((u,v) for u in (8,9) for v in range(10,15))
    if length:
        nx.add_cycle(g,range(15,15+length))
        g.add_edge(10,15)
    z0 = count(g.subgraph(range(15,len(g)))) if length else 1
    z = count(g.subgraph(range(10,len(g))))
    cells = [(0,1)]+[e for e in g.edges if e!=(0,1)]
    cells += [(8,),(9,)] + [(8,)]*extra
    c = 2**(2+extra)
    m = 2+2**(extra+1)
    # Hubs absent and one occupied, respectively.
    costs = 3*z*c+2*z0*m,64*z*c+z0*m
    return g,program(cells,inv),costs


def verify(rec,g,costs):
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    assert f.scalar==1 and nx.is_isomorphic(g,nx.Graph(a))
    ports = sorted(f.tables[f.at][0],key=lambda v:len(a[v]),reverse=True)
    assert eligible(w,a,ports) and [len(a[v]) for v in ports]==[7,6]
    assert [w[v] for v in ports]==[1,1]
    assert sorted(len(a[v]) for v,t in w.items() if t!=1)==[12,12]
    assert all(len(a[v])<=6 for v in w if w[v]==1 and v!=ports[0])
    true = F(costs[1-rec.inverted],sum(costs))
    first = marker_bounds(rec.triples,rec.marker)
    miss = abs(first.coin(rec).probability()-true)
    assert miss>F(1,4)
    for method,msg in [(spaced,"too close"),(stopped,"unpaid"),
                       (lambda r:RoutedLatin(r.triples,r.marker),"pendant")]:
        try:
            method(rec)
        except ValueError as err:
            assert msg in str(err),err
        else:
            raise AssertionError("expected prior refusal")
    coin,h,calls = estimate(rec)
    assert abs(coin.probability()-true)<=coin.error<F(1,4)
    print("cells/sign counts truth old-error bound h visits",first.cells,rec.inverted,
          costs,true,float(miss),float(coin.error),h,calls)
    return f


def bundles():
    for inv in (0,1):
        g,p,costs = example(inv)
        job,reader,obs,tap = carrier(p)
        rec = ReceivedJoin(reader,{},obs,tap)
        assert rec.program==p and rec.inverted==inv and rec.unit==job.ground_factor
        f = verify(rec,g,costs)
        assert exact(f)==costs
        assert F(*rec.floor_counts(costs))==F(*costs)**(-1 if inv else 1)
        print("N,measurements,tap",rec.law.N,len(obs),tap,flush=True)
        root = f.tables[f.at][0][0]
        rng = Random(490717)
        for use in (False,True):
            picked = [e for ids,tbl in f.tables for e in
                      rng.choice(tbl[tuple(int(use and v==root) for v in ids)])]
            word = rec.lift(picked,rng)
            n = rec.law.N
            bits = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
            names = 1^np.unpackbits(bits,bitorder="little")[:30*n]
            assert all(names[a-1]^names[b-1]==c for (a,b),c in obs)
            value = tuple(int(names[v-1]) for v in tap)
            assert value[0]^value[1]==int(not use)^inv
            spins = names.reshape(n,30).sum(axis=1)%2
            spin = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
            assert rec.law.energy(spin)==rec.law.floor
            print("physical",value,"floor",flush=True)
        del job,reader,obs,rec


def finite():
    for inv in (0,1):
        for length,extra in [(0,0),(0,2),(5,0),(13,1)]:
            g,p,costs = example(inv,length,extra)
            triples,mark = recover(p)
            r = SimpleNamespace(triples=triples,marker=mark,inverted=inv,
                                law=SimpleNamespace(q=F(1,1<<2000),N=10))
            f = verify(r,g,costs)
            if not length:
                assert exact(f)==costs
    g = nx.complete_graph(14)
    w = {v:F(1,2) for v in g}
    assert not eligible(w,g.adj,(0,1))
    g = nx.complete_graph(8)
    w = {v:F(1,2) if v else 1 for v in g}
    assert eligible(w,g.adj,(0,1))
    w[1] = 1
    assert not eligible(w,g.adj,(0,1))


if __name__=="__main__":
    if argv[1:]==["bundles"]:
        bundles()
    else:
        finite()
