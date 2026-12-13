"""Stop before two high contacts. The physical replay starts after frame recognition."""
from fractions import Fraction as F
from math import prod
from random import Random
from types import SimpleNamespace
from sys import argv

import networkx as nx
import numpy as np

from check_arm_layers_and_root_comparisons_on_weighted_prism_graphs import count
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_two_route_marker_odds_without_counting_prism_completions import flags,issue
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import estimate_received
from five_steps_between_seven_contact_prism_flags import estimate as spaced
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from stop_at_one_discount_on_the_measured_prism_flag_graph import (
    ReceivedJoin,active_graph,estimate,local,marker_bounds,
)


def example(exterior,inverted,first=False,duplicate=False):
    """Two common discounted hubs on five silent neighbors of the marked edge."""
    g = nx.Graph([(0,1),(7,8)])
    g.add_edges_from((u,v) for u in (0,1,7,8) for v in range(2,7))
    g.update(nx.relabel_nodes(exterior,{j:j+9 for j in range(len(exterior))}))
    g.add_edges_from((u,v+9) for u in (7,8) for v in exterior)
    extra = [(7,),(8,)]
    z = count(exterior)
    if first:
        # A third seven on the measured edge. Exactly one exterior vertex.
        assert len(exterior)==1
        nx.add_cycle(g,range(2,7))
        g.add_edge(1,9)
        extra.append((1,))
        costs = 8*(z+1)+4*(count(exterior,[0])+1),8*(11*z+1)
    else:
        costs = 8*(z+1),4*(32*z+1)
    cells = [(0,1)]+[e for e in g.edges if e!=(0,1)]
    if duplicate:
        cells += cells[1:4]
    cells += extra
    triples = flags(cells)
    default = set()
    for i,e in enumerate(cells):
        s = 0 if inverted or 0 not in e else e.index(0)+1
        default.update(9*i+3*j+(j+s)%3 for j in range(3))
    return g,issue(triples,0,default),costs


def test(rec,g,costs,first):
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    assert nx.is_isomorphic(g,nx.Graph(a)) and f.scalar==1
    assert sorted(w.values())==[F(1,2)]*(2+first)+[1]*(len(g)-2-first)
    ports,_ = f.tables[f.at]
    b = marker_bounds(rec.triples,rec.marker)
    assert b.kind=="00" and b.coin(rec).error>F(1,4)
    for method,why in [(estimate_received,"more than five"),(spaced,"too close"),
                       (lambda r:RoutedLatin(r.triples,r.marker),"pendant")]:
        try:
            method(rec)
        except ValueError as e:
            assert why in str(e),e
        else:
            raise AssertionError("earlier reader unexpectedly covered this input")
    true = F(costs[1-rec.inverted],sum(costs))
    miss = abs(b.coin(rec).probability()-true)
    if not first:
        assert miss>F(255,1000)
    coin,h,calls = estimate(rec)
    assert abs(coin.probability()-true)<=coin.error<F(1,4)
    # Replacing adjacency of every discounted vertex by an exception also works.
    visible = {v:a[v] for v in a if w[v]==1 and len(a[v])<=6}
    interval,_,cut = local(w,visible,ports,9 if first else 8)
    assert len(cut)==2+first
    assert interval[0]<=F(costs[1],sum(costs))<=interval[1]
    small,_,_ = local(w,visible,ports,9 if first else 8,promised=True)
    assert small[0]<=interval[0]<=interval[1]<=small[1] and small[1]-small[0]<F(1,2)
    print("cells,sign,max degree,counts,XOR,old miss,new bound,depth,calls",
          b.cells,rec.inverted,max(map(len,a.values())),costs,true,
          float(miss),float(coin.error),h,calls,flush=True)
    return f


def exact(f):
    # Exhaustive floor check from recovered rotations only, ignoring analytic counts.
    total = [0,0]
    for mask in range(1<<len(f.weights)):
        n = 1
        member = None
        for i,(ports,table) in enumerate(f.tables):
            row = table.get(tuple(mask>>v&1 for v in ports),())
            if not row:
                break
            n *= len(row)
            if i==f.at:
                assert len(row)==1
                member = int(f.marker in row[0])
        else:
            total[member] += n
    return tuple(total)


def bundles():
    for first,exterior in [(False,nx.cycle_graph(5)),(True,nx.empty_graph(1))]:
        for inv in (False,True):
            g,p,z = example(exterior,inv,first)
            job,reader,obs,tap = carrier(p)
            rec = ReceivedJoin(reader,{},obs,tap)
            assert rec.program==p and rec.inverted==inv and rec.unit==job.ground_factor
            f = test(rec,g,z,first)
            assert z==exact(f)
            assert F(*rec.floor_counts(z))==F(*z)**(-1 if inv else 1)
            print("N,measurements,tap",rec.law.N,len(obs),tap,flush=True)
            root = f.tables[f.at][0][0]
            rng = Random(72721)
            for use in (False,True):
                picked = [e for ids,tbl in f.tables for e in
                          rng.choice(tbl[tuple(int(use and v==root) for v in ids)])]
                word = rec.lift(picked,rng)
                n = rec.law.N
                bits = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
                names = 1^np.unpackbits(bits,bitorder="little")[:30*n]
                assert all(names[a-1]^names[b-1]==c for (a,b),c in obs)
                value = tuple(int(names[v-1]) for v in tap)
                assert value[0]^value[1]==int(not use)^int(inv)
                spins = names.reshape(n,30).sum(axis=1)%2
                spin = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
                assert rec.law.energy(spin)==rec.law.floor
                print("physical",value,"floor",flush=True)
            del rec,reader,job


def finite():
    from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
    for ext in [nx.empty_graph(1), nx.cycle_graph(5), nx.cycle_graph(9),
                nx.disjoint_union(nx.cycle_graph(5),nx.complete_graph(8))]:
        for inv in (False,True):
            first = len(ext)==1
            g,p,z = example(ext,inv,first,duplicate=inv)
            tr,m = recover(p)
            r = SimpleNamespace(triples=tr,marker=m,inverted=inv,
                                law=SimpleNamespace(q=F(1,1<<2000),N=10))
            f = test(r,g,z,first)
            if len(g)<=14:
                assert exact(f)==z
    rng = Random(359)
    total = 0
    for g in nx.graph_atlas_g():
        if not g.edges:
            continue
        ports = next(iter(g.edges))
        a = {v:set(g[v]) for v in g}
        for ones in (1,2):
            w = {v:F(1,1<<rng.choice([0,0,0,1,2])) for v in g}
            w[ports[0]],w[ports[1]] = 1,F(1,3-ones)
            values = {s:prod(w[v] for v in g if s>>v&1) for s in range(1<<len(g))
                      if all(not (s>>u & s>>v & 1) for u,v in g.edges)}
            p = F(sum(m for s,m in values.items() if all(not (s>>u & 1) for u in ports)),
                  sum(values.values()))
            (lo,hi),_,_ = local(w,a,ports,10-ones,promised=True)
            assert lo<=p<=hi and hi-lo<F(499285,10**6)
            total += 1
    print("exact small rates",total)
    # A single missing unary may let the search reach a sixth child.
    g = nx.complete_graph(8)
    try:
        local({v:1 for v in g},{v:set(g[v]) for v in g},(0,1),8)
    except ValueError as e:
        assert "unpaid" in str(e)
    else:
        raise AssertionError("missing discount went unnoticed")


if __name__=="__main__":
    if argv[1:]==["bundles"]:
        bundles()
    else:
        finite()
