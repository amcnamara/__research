"""Two 14-flag source graphs with the same marked contact on a decoded physical frame."""

from fractions import Fraction as F
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_the_error_threshold_at_seven_contacts_per_prism_flag import declined
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import estimate_received
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from the_error_threshold_at_seven_contacts_per_prism_flag import decide,precision
from two_route_marker_odds_without_counting_prism_completions import estimate
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def example(cliques):
    if not cliques:
        return nx.complete_bipartite_graph(7,7)
    g = nx.disjoint_union(nx.complete_graph(7),nx.complete_graph(7))
    g.add_edges_from((i,i+7) for i in range(7))
    return g


def emit(cliques,inverted):
    g = example(cliques)
    g.remove_edge(0,7)
    return unit_contacts(((0,7),*g.edges),inverted=inverted).program


def inspect(rec,tap,obs,cliques):
    f = RotationFactors(rec.triples,rec.marker)
    g = nx.Graph(f.edges)
    a,b = f.tables[f.at][0]
    assert nx.is_isomorphic(g,example(cliques))
    assert len(g)==14 and len(f.edges)==49 and all(d==7 for v,d in g.degree)
    assert nx.is_bipartite(g)==(not cliques)
    # All masks of the exposed pair, including 11 after removing just the mark.
    g.remove_edge(a,b)
    labels = list(g)
    masses = [0]*4
    opts = [[],[]]
    for bits in range(1<<14):
        active = {v for i,v in enumerate(labels) if (bits>>i)&1}
        if any(u in active and v in active for u,v in g.edges):
            continue
        k = int(a in active)+2*int(b in active)
        masses[k] += 1
        if k<3:
            choice = [e for (x,y),table in f.tables
                      for e in table[int(x in active),int(y in active)][0]]
            opts[int(f.marker in choice)].append(choice)
    assert masses==([43,7,7,1] if cliques else [127,64,64,1])
    counts = tuple(map(len,opts))
    if cliques:
        declined(lambda:RoutedLatin(rec.triples,rec.marker),"pendant or twin")
    else:
        assert RoutedLatin(rec.triples,rec.marker).counts()==counts
    declined(lambda:estimate_received(rec),"more than five")
    old = estimate(rec)[1]
    new = decide(rec.triples,rec.marker).coin(rec)
    first,second = rec.floor_counts(counts)
    p = F(second,first+second)
    assert p==F(counts[1^int(rec.inverted)],sum(counts))
    q = rec.law.q
    extra = rec.fiber.lift_count*rec.fiber.logical_count
    assert (extra<<2000)*q.numerator<(first+second)*q.denominator
    assert abs(old.probability()-p)+F(1,1<<2000)<F(1,4)
    assert abs(new.probability()-p)<new.error<precision()[0]
    print("inversion, cliques, tap, open counts, actual ground, prior, endpoint",
          rec.inverted,cliques,tap,masses,p,
          round(float(old.probability()),10),round(float(new.probability()),10),flush=True)
    r = Random(7081)
    for bit in (0,1):
        word = rec.lift(r.choice(opts[bit]),r)
        sites = 30*rec.law.N
        data = np.frombuffer(word.to_bytes((sites+7)//8,"little"),dtype=np.uint8)
        names = 1^np.unpackbits(data,bitorder="little")[:sites]
        assert all(names[x-1]^names[y-1]==z for (x,y),z in obs)
        taps = tuple(int(names[x-1]) for x in tap)
        assert taps[0]^taps[1]==bit^rec.inverted
        parities = names.reshape(rec.law.N,30).sum(axis=1)%2
        spin = int.from_bytes(np.packbits(parities,bitorder="little").tobytes(),"little")
        assert rec.law.energy(spin)==rec.law.floor
        print("N, comparisons, membership, physical",rec.law.N,len(obs),bit,taps,flush=True)


def replay(inverted):
    prev = None
    for cliques in (False,True):
        p = emit(cliques,inverted)
        job,reader,obs,tap = carrier(p)
        rec = ReceivedJoin(reader,{},obs,tap)
        assert rec.program==p and rec.inverted==inverted and rec.unit==job.ground_factor
        if prev:
            old,probe,checks = prev
            assert probe==tap and old==p.default
            assert all(x[1]==y[1] and b==c for (x,b),(y,c) in zip(checks,obs,strict=True))
            print("partners changed",sum(x!=y for x,y in zip(checks,obs)),flush=True)
        inspect(rec,tap,obs,cliques)
        prev = p.default,tap,obs
        del rec,reader,job


if __name__=="__main__":
    for sign in (False,True):
        replay(sign)
