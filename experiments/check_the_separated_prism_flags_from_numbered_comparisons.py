"""Directed odds and physical taps, beginning at the decoded numbered frame."""
from math import prod
from random import Random
from sys import argv

import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import estimate_received
from the_error_threshold_at_seven_contacts_per_prism_flag import decide
from fractions import Fraction as F
import networkx as nx
from types import SimpleNamespace

from five_steps_between_seven_contact_prism_flags import (
    ReceivedJoin,RotationFactors,active_graph,estimate,interval,marker_bounds,separated,
)
from check_arm_layers_and_root_comparisons_on_weighted_prism_graphs import count
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def dense():
    g = nx.Graph()
    g.add_edges_from((0,i) for i in range(1,8))
    g.add_edges_from((1,i) for i in range(2,7))
    g.add_edges_from((i,j) for i in range(2,8) for j in range(i+1,8) if i^j!=1)
    return g


def chain(length,extra=False):
    g = nx.disjoint_union(nx.wheel_graph(7),nx.wheel_graph(7))
    g.add_edges_from((1,v) for v in (3,4))
    if extra:
        g.add_edges_from(((14,6),(2,5)))
    else:
        g.add_edge(1,5)
    nx.add_path(g,[0,*range(14,14+length-1),7])
    return g


def test_receiver(g,rec,ok,prunable):
    fv = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(fv)
    assert all(x==1 for x in w.values()) and nx.is_isomorphic(g,nx.Graph(a))
    assert separated(a)==ok
    z = count(g)
    m = count(g,[0,1])
    mark = (z-m,m)
    rate = F(mark[int(not rec.inverted)],z)
    first = marker_bounds(rec.triples,rec.marker)
    assert first.kind=="00" and first.coin(rec).error>F(1,4)
    try:
        assert RoutedLatin(rec.triples,rec.marker).counts()==mark and prunable
    except ValueError as e:
        assert not prunable and "pendant" in str(e)
    try:
        estimate_received(rec)
    except ValueError as e:
        assert "more than five" in str(e)
    else:
        raise AssertionError("six-child root accepted by the five-child test")
    previous = decide(rec.triples,rec.marker).coin(rec)
    assert abs(rate-previous.probability())<=previous.error
    if first.degree==(6,4):
        assert previous.error>F(1,4)
    try:
        coin,depth,calls = estimate(rec)
    except ValueError as e:
        assert not ok and "too close" in str(e)
        return
    assert ok and abs(rate-coin.probability())<=coin.error<F(1,4)
    print("sign,cells,counts,XOR",rec.inverted,len(g.edges),mark,rate,
          "base,seven,spaced errors",*(float(c.error) for c in (first.coin(rec),previous,coin)),
          "depth,visits",depth,calls,flush=True)


def numbered(sign,extra):
    g = chain(5,extra)
    src = unit_contacts(g.edges,inverted=sign)
    job,reader,obs,tap = carrier(src.program)
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.inverted==sign and rec.unit==job.ground_factor and rec.program==src.program
    test_receiver(g,rec,True,False)
    expected = (391,1508) if extra else (242,1937)
    assert (count(g),count(g,[0,1]))==(sum(expected),expected[1])
    assert F(*rec.floor_counts(expected))==F(*expected)**(-1 if sign else 1)
    print("N,observations,tap",rec.law.N,len(obs),tap,flush=True)
    f = RotationFactors(rec.triples,rec.marker)
    x = f.tables[f.at][0][0]
    rng = Random(1402)
    for chosen in (True,False):
        picked = [e for ids,tbl in f.tables for e in
                  tbl[tuple(int(chosen and a==x) for a in ids)][0]]
        word = rec.lift(picked,rng)
        n = rec.law.N
        bits = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
        names = 1^np.unpackbits(bits,bitorder="little")[:30*n]
        assert all(names[a-1]^names[b-1]==c for (a,b),c in obs)
        value = tuple(int(names[v-1]) for v in tap)
        assert value[0]^value[1]==int(not chosen)^int(sign)
        spins = names.reshape(n,30).sum(axis=1)%2
        spin = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
        assert rec.law.energy(spin)==rec.law.floor
        print("physical bits",value,"zero excess",flush=True)


def weighted():
    # Check high-degree revisits and ordinary cyclic graphs against exact Z.
    rng = Random(715)
    tests = 0
    for g in [*nx.graph_atlas_g(),dense(),chain(5)]:
        if not g.edges:
            continue
        w = {v:F(1,1<<rng.randrange(4)) for v in g}
        a = {v:set(g[v]) for v in g}
        assert separated(a)
        ports = (2,4) if len(g)==8 else next(iter(g.edges))
        assert g.has_edge(*ports)
        if len(g)>8:
            # Independent rational Z by deletion.
            def total(vs):
                if not vs:
                    return F(1)
                v = min(vs)
                return total(vs-{v})+w[v]*total(vs-{v}-a[v])
            target = total(set(g)-set(ports))/total(set(g))
        else:
            weights = {s:prod(w[v] for v in g if (s>>v)&1) for s in range(1<<len(g))
                       if all(not (s>>i & s>>j & 1) for i,j in g.edges)}
            target = F(sum(p for s,p in weights.items() if all(not ((s>>v)&1) for v in ports)),
                       sum(weights.values()))
        for h in (0,1,2,3):
            (lo,hi),_ = interval(w,a,ports,h)
            assert lo<=target<=hi
            tests += 1
    print("exact weighted tests",tests)


if __name__=="__main__":
    if argv[1:]:
        assert argv[1:]==["numbered"]
        for extra in (True,False):
            for sign in (False,True):
                numbered(sign,extra)
    else:
        for g,ok,prunable in [(dense(),True,True),(chain(4,True),False,False),
                              (chain(5,True),True,False),(chain(5),True,False)]:
            p = unit_contacts(g.edges)
            test_receiver(g,SimpleNamespace(triples=p.triples,marker=0,
                          law=SimpleNamespace(N=1,q=F(1,1<<1000)),inverted=True),ok,prunable)
        weighted()
