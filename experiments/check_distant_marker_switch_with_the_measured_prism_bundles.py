"""Predecoded numbered bundle replay. The emitter supplies the recognized prism and frame."""

from fractions import Fraction
from random import Random
from types import SimpleNamespace

import numpy as np

from check_routed_latin_marker_from_both_sides_of_a_dense_grid import control,programs,row_distance
from few_field_draws_from_numbered_ornamented_sat_stars import OrdinarySpinLaw
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin


def carrier(program):
    job = program.prism()
    graph = job.prism
    n = len(graph)+12*graph.number_of_edges()
    gauges = [0]*n
    law = OrdinarySpinLaw(graph,range(n),list(graph.edges()),gauges,0,grid_weight(COLD_CELL)**(2*n+31))
    law.shore,law.uncut = law._reference_cut(graph)
    ref = SimpleNamespace(nodes=range(n),spins=law,sites=30*n,fixed_word=0,gauge=gauges,
                          bundle_sites=[range(30*i,30*i+30) for i in range(n)])
    native = SimpleNamespace(sites=range(30*n),mapping=range(1,30*n+1))
    reader = SimpleNamespace(native=native,read_pins=lambda p:p,condition=lambda p:ref)
    obs = [((30*u+k+1,30*v+k+1),b if k==0 else 0)
           for u,v,b in job.checks for k in range(30)]
    k,phase = job.probe
    obs.extend(((30*k+i+1,30*k+i+2),phase if i==0 else 0) for i in range(0,28,2))
    tap = (30*k+29,30*k+30)
    Random(881711).shuffle(obs)
    return job,reader,obs,tap


def audit(job):
    previous = None
    raw_spin = None
    probabilities = []
    for i,s in enumerate(programs(job)):
        g = s.program
        old,reader,obs,tap = carrier(g)
        if previous is not None:
            rows,pair = previous
            assert pair==tap
            assert sum(a!=b for a,b in zip(obs,rows,strict=True))==240
            assert all(a[1]==b[1] and x==y for (a,x),(b,y) in zip(obs,rows,strict=True))
            assert raw_spin==g.ground(g.default)
        previous,raw_spin = (obs,tap), g.ground(g.default)
        print("setting, size, addresses, names",i,job.parameters,len(obs),tap,flush=True)
        rec = ReceivedJoin(reader,{},obs,tap)
        assert rec.program==g and not rec.inverted
        assert rec.unit==old.ground_factor
        rule = RoutedLatin(rec.triples,rec.marker)
        assert rule.counts()==job.expected[i]
        masses = rec.floor_counts(rule.counts())
        prob = Fraction(masses[1],sum(masses))
        lo,hi = rec.interval(rule.counts())
        probabilities.append((lo,hi))
        assert lo<=prob<=hi and hi-lo<Fraction(1,1<<2000)
        n = rec.law.N
        assert rec.fiber.lift_count==1<<(29*(n-len(old.checks))-14)
        print("N, C bits, lift bits, counts, probability",n,rec.unit.bit_length(),
              rec.fiber.lift_count.bit_length()-1,rule.counts(),prob,flush=True)
        rng = Random(1357+i)
        for bit in (0,1,None):
            x = (rec.draw(rule.counts(),rule.draw,rng) if bit is None else
                 rec.lift(rule.draw(rng,bit=bit),rng))
            data = np.frombuffer(x.to_bytes((30*n+7)//8,'little'),dtype=np.uint8)
            names = 1^np.unpackbits(data,bitorder="little")[:30*n]
            assert all(names[a-1]^names[b-1]==target for (a,b),target in obs)
            answer = int(names[tap[0]-1]^names[tap[1]-1])
            assert bit is None or answer==bit
            parities = names.reshape(n,30).sum(axis=1)%2
            word = int.from_bytes(np.packbits(parities,bitorder="little").tobytes(),"little")
            delta = rec.law.energy(word)-rec.law.floor
            assert delta>=0 and (bit is None or not delta)
            print("chosen, observed XOR, spin excess",bit,answer,delta,flush=True)
        del rec,reader
    assert probabilities[1][0]-probabilities[0][1] > Fraction(1,2)


if __name__=="__main__":
    import sys
    t = int(sys.argv[1]) if len(sys.argv)>1 else 2
    audit(control(t,4,t))
