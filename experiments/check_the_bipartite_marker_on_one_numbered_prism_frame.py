"""Predecoded one-shore prism and frame. Compare two bank sizes at identical tap names."""

from fractions import Fraction as F
from random import Random

import networkx as nx
import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from reading_bipartite_counts_at_one_both_absent_rotation import (
    BipartiteRotation,counts,draw_exterior,mirror,reduced)
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts
from weighted_order_ideals_on_measured_prism_implications import remove_implied


def bis(g):
    """Enumerate one side independently of the bank construction."""
    a,b = reduced(g)
    isolates = len(g)-len(a)-len(b)
    if len(a)>len(b):
        a,b = b,a
    z = 0
    for mask in range(1<<len(a)):
        blocked = set()
        for i,v in enumerate(a):
            if mask>>i&1:
                blocked.update(g[v])
        z += 1<<(len(b)-len(blocked))
    return z<<isolates


def check(d):
    previous = None
    for t in (1,2):
        src = unit_contacts(mirror(nx.path_graph(2),1,t,d,pad=2))
        p = src.program
        old,reader,obs,tap = carrier(p)
        floor = p.ground(p.default)
        if previous is not None:
            rows,pair,common = previous
            assert tap==pair and common==floor
            assert all(a[1]==b[1] and x==y for (a,x),(b,y) in zip(obs,rows,strict=True))
            print("changed partners",sum(a!=b for a,b in zip(obs,rows,strict=True)),flush=True)
        previous = obs,tap,floor
        model = ReceivedJoin(reader,{},obs,tap)
        assert model.program==p and model.inverted
        assert model.unit==old.ground_factor
        try:
            remove_implied(set(model.shore.sign),model.shore.tables)
        except ValueError as exc:
            assert "expected binary services" in str(exc)
        else:
            raise AssertionError("previous order reader unexpectedly accepts the ternary services")
        src = BipartiteRotation(model.triples,model.marker)
        masses,draw = src.conditioned(bis)
        earlier = RoutedLatin(model.triples,model.marker)
        assert masses==earlier.counts()==counts(3,1,1,t,d)
        a,b = model.floor_counts(masses)
        prob = F(b,a+b)
        assert prob==F(masses[0],sum(masses))
        # Test the full thermal interval width before reducing million-bit endpoint fractions.
        q = model.law.q
        tails = model.fiber.lift_count*model.fiber.logical_count
        assert (tails<<2000)*q.numerator < (a+b)*q.denominator
        n = model.law.N
        print("d, t, N, observations, tap, counts, XOR",d,t,n,len(obs),tap,masses,prob,flush=True)
        rng = Random(765+t)
        draws = [0]
        def perturbed(g,relative,failure):
            assert relative==failure
            draws[0] += 1
            return (1+(-1)**draws[0]*relative)*bis(g)

        for raw in (model.draw(masses,draw,rng),draw_exterior(model,rng,perturbed,F(1,4))):
            data = np.frombuffer(raw.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
            names = 1^np.unpackbits(data,bitorder="little")[:30*n]
            assert all(names[x-1]^names[y-1]==b for (x,y),b in obs)
            parities = names.reshape(n,30).sum(axis=1)%2
            w = int.from_bytes(np.packbits(parities,bitorder="little").tobytes(),"little")
            gap = model.law.energy(w)-model.law.floor
            bit = int(names[tap[0]-1]^names[tap[1]-1])
            assert gap>=0
            print("lifted XOR, excess",bit,gap,flush=True)
        assert 3<=draws[0]<=3+2*len(src.graph)
        del model,reader


if __name__=="__main__":
    import sys
    check(int(sys.argv[1]) if len(sys.argv)>1 else 4)
