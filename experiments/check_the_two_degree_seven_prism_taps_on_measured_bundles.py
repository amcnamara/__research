"""Two symmetric rooted bicliques on 25 cells, from the decoded prism and frame."""

from fractions import Fraction as F
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from reading_bipartite_counts_at_one_both_absent_rotation import BipartiteRotation
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from two_route_marker_odds_without_counting_prism_completions import marker_bounds
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def joined(big,inverted):
    a,b = (2,6) if big else (6,2)
    g = nx.complete_bipartite_graph(a,b)
    both = nx.disjoint_union(g,g)
    src = unit_contacts([(0,8),*both.edges],inverted=inverted)
    off,on = (1<<(a-1))+(1<<b)-1,1<<(a-1)
    return src.program,(2*off*on,off*off)


def physical(inverted):
    previous = None
    for i in (False,True):
        p,counts = joined(i,inverted)
        job,reader,obs,tap = carrier(p)
        common = p.ground(p.default)
        model = ReceivedJoin(reader,{},obs,tap)
        assert model.program==p and model.inverted==inverted and model.unit==job.ground_factor
        src = BipartiteRotation(model.triples,model.marker)
        rule = RoutedLatin(model.triples,model.marker)
        assert rule.counts()==counts
        assert src.graph.number_of_edges()==len(src.edges)==25
        assert max(dict(src.graph.degree()).values())==6+i
        assert max(len(r) for r in circuit_sizes(src))<=7
        answer = F(counts[int(not inverted)],sum(counts))
        bounds = marker_bounds(model.triples,model.marker)
        assert bounds.kind=="00" and bounds.degree==((6,6) if i else (2,2))
        assert abs(bounds.coin(model).probability()-answer)<F(1,4)
        a,b = model.floor_counts(counts)
        assert F(b,a+b)==answer
        q = model.law.q
        tail = model.fiber.lift_count*model.fiber.logical_count
        assert (tail<<2000)*q.numerator < (a+b)*q.denominator
        if previous:
            comp,orig,probe,earlier = previous
            assert common==orig and tap==probe
            assert all(e[1]==f[1] and h==k for (e,h),(f,k) in zip(obs,comp,strict=True))
            print("partner changes",sum(x!=y for x,y in zip(obs,comp,strict=True)),flush=True)
            assert abs(answer-earlier)>F(1,2)+F(1,12)
        previous = obs,common,tap,answer
        print("inversion, N, observations, names, counts, XOR",inverted,
              model.law.N,len(obs),tap,counts,answer,flush=True)
        rng = Random(6011+i)
        for member in (0,1):
            w = model.lift(rule.draw(rng,bit=member),rng)
            data = np.frombuffer(w.to_bytes((30*model.law.N+7)//8,"little"),dtype=np.uint8)
            names = 1^np.unpackbits(data,bitorder="little")[:30*model.law.N]
            assert all(names[x-1]^names[y-1]==z for (x,y),z in obs)
            parities = names.reshape(model.law.N,30).sum(axis=1)%2
            spin = int.from_bytes(np.packbits(parities,bitorder="little").tobytes(),"little")
            bit = int(names[tap[0]-1]^names[tap[1]-1])
            assert bit==member^int(inverted) and model.law.energy(spin)==model.law.floor
            print("selected membership and checked XOR",member,bit,flush=True)
        del model,reader


def circuit_sizes(src):
    return [[c for c,i in src.group.items() if i==g] for g in src.graph]


if __name__=="__main__":
    import sys
    if len(sys.argv)>1:
        physical(bool(int(sys.argv[1])))
    else:
        for sign in (False,True):
            physical(sign)
