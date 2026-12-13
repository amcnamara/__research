"""Two complete signed observations per control on a decoded 76,988-bundle frame."""

from fractions import Fraction as F
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_the_error_threshold_at_seven_contacts_per_prism_flag import declined
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import estimate_received
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from the_error_threshold_at_seven_contacts_per_prism_flag import decide,precision,two_names
from two_route_marker_odds_without_counting_prism_completions import estimate
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def issue(rim,inverted):
    g = nx.cycle_graph(6) if rim else nx.disjoint_union(nx.cycle_graph(3),nx.cycle_graph(3))
    g.add_edges_from((6,v) for v in range(6))
    both = nx.disjoint_union(g,g)
    return unit_contacts([(6,13),*both.edges],inverted=inverted).program


def inspect(model,tap,obs,rim):
    f = RotationFactors(model.triples,model.marker)
    g = nx.Graph(f.edges)
    assert len(g)==14 and g.number_of_edges()==25
    groups = list(g)
    opts = [[],[]]
    # Direct enumeration over all fourteen acquired flags, separately from the reader.
    for w in range(1<<len(groups)):
        active = {v for i,v in enumerate(groups) if (w>>i)&1}
        if any(x in active and y in active for x,y in f.edges):
            continue
        edges = [e for (a,b),table in f.tables
                 for e in table[int(a in active),int(b in active)][0]]
        opts[int(f.marker in edges)].append(edges)
    counts = tuple(map(len,opts))
    z = 18 if rim else 16
    assert counts==(2*z,z*z)
    if rim:
        declined(lambda:RoutedLatin(model.triples,model.marker),"pendant or twin")
    else:
        assert RoutedLatin(model.triples,model.marker).counts()==counts
    declined(lambda:estimate_received(model),"more than five")
    decision = decide(model.triples,model.marker)
    coin = decision.coin(model)
    old = estimate(model)[1]
    first,second = model.floor_counts(counts)
    p = F(second,first+second)
    assert p==F(2 if model.inverted else z,z+2)
    q = model.law.q
    tail = model.fiber.lift_count*model.fiber.logical_count
    assert (tail<<2000)*q.numerator<(first+second)*q.denominator
    assert abs(old.probability()-p)+F(1,1<<2000)<F(1,4)
    assert abs(coin.probability()-p)+F(1,1<<2000)<coin.error<precision()[0]
    r = Random(6180)
    assert two_names(model,r)==coin.draw(Random(6180))
    print("inverted, rim, tap, counts, true floor, old, new, depth",
          model.inverted,rim,tap,counts,p,float(old.probability()),float(coin.probability()),
          decision.depth,flush=True)
    for bit in (0,1):
        w = model.lift(r.choice(opts[bit]),r)
        data = np.frombuffer(w.to_bytes((30*model.law.N+7)//8,"little"),dtype=np.uint8)
        names = 1^np.unpackbits(data,bitorder="little")[:30*model.law.N]
        assert all(names[x-1]^names[y-1]==z for (x,y),z in obs)
        taps = tuple(int(names[x-1]) for x in tap)
        assert taps[0]^taps[1]==bit^model.inverted
        parities = names.reshape(model.law.N,30).sum(axis=1)%2
        spin = int.from_bytes(np.packbits(parities,bitorder="little").tobytes(),"little")
        assert model.law.energy(spin)==model.law.floor
        print("N, comparisons, membership, physical",model.law.N,len(obs),bit,taps,flush=True)


def main(inverted):
    prev = None
    for rim in (False,True):
        p = issue(rim,inverted)
        job,reader,obs,tap = carrier(p)
        model = ReceivedJoin(reader,{},obs,tap)
        assert model.program==p and model.inverted==inverted and model.unit==job.ground_factor
        if prev:
            old,probe,checks = prev
            assert probe==tap and old==p.default
            assert all(x[1]==y[1] and b==c for (x,b),(y,c) in zip(checks,obs,strict=True))
            print("partners changed",sum(x!=y for x,y in zip(checks,obs)),flush=True)
        inspect(model,tap,obs,rim)
        prev = p.default,tap,obs
        del reader,model,job


if __name__=="__main__":
    for sign in (False,True):
        main(sign)
