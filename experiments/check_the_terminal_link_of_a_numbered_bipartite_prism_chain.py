"""An ordered pair of exposed blocks on an already decoded, pinned numbered frame."""

from fractions import Fraction as F
from random import Random

import networkx as nx
import numpy as np

from check_both_boundaries_of_bipartite_prism_chains import inspect,masses
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_the_error_threshold_at_seven_contacts_per_prism_flag import declined
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import estimate_received
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from the_error_threshold_at_seven_contacts_per_prism_flag import decide,precision
from two_bipartite_ports_at_a_seven_regular_prism_rotation import extend,close_contacts,unit_contacts
from two_route_marker_odds_without_counting_prism_completions import estimate


def program(switched,inverted):
    graph = nx.Graph()
    x,y = extend(graph,2)
    edges = [tuple(sorted(e)) for e in close_contacts(graph,x,y)]
    if switched:
        edges[edges.index((1,8))] = 1,22
        edges[edges.index((15,22))] = 15,8
    return unit_contacts(edges,inverted=inverted).program


def replay(switched,inverted):
    p = program(switched,inverted)
    job,reader,obs,tap = carrier(p)
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.program==p and rec.inverted==inverted and rec.unit==job.ground_factor
    f,g,x,y = inspect(rec.triples,rec.marker)
    a,b,c,d = masses(g,x,y)
    assert (a,b,c,d)==((28479,11360,11360,3200) if switched else (32385,12351,12351,4224))
    declined(lambda:RoutedLatin(rec.triples,rec.marker),"pendant or twin")
    declined(lambda:estimate_received(rec),"more than five")
    old = estimate(rec)[1]
    endpoint = decide(rec.triples,rec.marker).coin(rec)
    first,second = rec.floor_counts((b+c,a))
    truth = F(second,first+second)
    assert truth==F(b+c if inverted else a,a+b+c)
    q = rec.law.q
    extra = rec.fiber.lift_count*rec.fiber.logical_count
    assert (extra<<2000)*q.numerator<(first+second)*q.denominator
    assert abs(old.probability()-truth)+F(1,1<<2000)<F(1,4)
    assert abs(endpoint.probability()-truth)<endpoint.error<precision()[0]
    print("switch, inversion, bundles, pairs, tap, XOR, prior, endpoint",int(switched),
          int(inverted),rec.law.N,len(obs),tap,truth,round(float(old.probability()),10),
          round(float(endpoint.probability()),10),flush=True)
    for index,active in enumerate([set(),{x},{y}]):
        subset = [e for (u,v),t in f.tables for e in t[int(u in active),int(v in active)][0]]
        w = rec.lift(subset,Random(300+index))
        n = rec.law.N*30
        ints = np.frombuffer(w.to_bytes((n+7)//8,"little"),dtype=np.uint8)
        names = 1^np.unpackbits(ints,bitorder="little")[:n]
        assert all(names[u-1]^names[v-1]==bit for (u,v),bit in obs)
        a,b = map(lambda v:int(names[v-1]),tap)
        assert (a^b)==((index==0)^inverted)
        odd = names.reshape(rec.law.N,30).sum(axis=1)%2
        spin = int.from_bytes(np.packbits(odd,bitorder="little").tobytes(),"little")
        assert rec.law.energy(spin)==rec.law.floor
        print("endpoint choice, names",index,(a,b),flush=True)
    return tap,p,tuple(job.checks)


def main():
    for inv in (True,False):
        a,b,c = replay(False,inv)
        x,y,z = replay(True,inv)
        assert a==x and b.default==y.default
        diff = sum(u!=v for u,v in zip(b.successor,y.successor,strict=True))
        assert all(r[2]==s[2] for r,s in zip(c,z,strict=True))
        print("changed slots and measured pairs",diff,30*sum(r!=s for r,s in zip(c,z)),flush=True)


if __name__=="__main__":
    main()
