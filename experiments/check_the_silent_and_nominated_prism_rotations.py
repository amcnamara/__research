"""Price a silent rotation next to the cheap nomination rule, starting from a signed print."""
from dataclasses import replace
from fractions import Fraction
from random import Random
from sys import argv

from independent_sets_on_paired_rotation_contacts import assignments,PairedRotations
from named_prism_samples_from_two_nominated_rotations import thermal,activation_probability,third_probability
from outdegree_two_conflicts_on_reciprocal_prism_cells import close_perturbation
from packed_numbered_prism_three_cycle_inputs import PackedReader,emit_series,repair
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from shared_color_completions_at_the_prism_marker import SharedColorTable


def compare(decorated):
    a,b = close_perturbation()
    variants = (a,b,replace(a,inverted=False),replace(b,inverted=False))
    rows,pins,series = emit_series(variants,decorated,75309)
    reader = PackedReader(rows)
    assert len(rows)==40508*(750 if decorated else 570)
    for i,(obs,tap) in enumerate(series):
        m = ReceivedJoin(reader,pins,obs,tap)
        quotient = PairedRotations(m.triples,m.marker)
        exact = SharedColorTable(m.triples,m.marker)
        assert m.program==variants[i] and m.unit==(1<<162)*3**6 and m.fiber.lift_count==1<<161864
        assert m.inverted==(i<2)
        counts = exact.counts()
        assert counts==((2,1),(0,1),(2,1),(1,0))[i]
        measured = counts[::-1] if m.inverted else counts
        assert m.floor_counts(counts)==tuple(m.unit*m.fiber.lift_count*x for x in measured)
        normalized = {(tuple(sorted(p)),q) for p,q in obs}
        if i%2==0:
            original = normalized,tap
        else:
            assert len(original[0]-normalized)==240 and original[1]==tap
        lo,hi = m.interval(counts)
        third = third_probability(m)
        assert max(abs(lo-third),abs(hi-third))<=Fraction(1,3)
        if i>=2:
            p = activation_probability(m)
            assert max(abs(lo-p),abs(hi-p))<=Fraction(1,4)
        else:
            assert quotient.arity==0
        print("signed",decorated,i,"edge and XOR counts",counts,measured,tap,flush=True)

        def score(bit,name,stage):
            cost,w = reader.native.complete(name)
            assert all(w[k]==b for k,b in pins.items())
            assert all(w[x]^w[y]==c for (x,y),c in obs)
            output = int(w[tap[0]]^w[tap[1]])
            assert bit==output or bit is None
            first,full = reader.native.prices(w,2*reader.n+31)
            assert first==cost
            print(stage,output,cost,full,flush=True)
            return output

        rng = Random(34503+i)
        def direct_count(graph,_epsilon,_failure,_rng):
            return sum(1 for _ in assignments(graph))
        name = thermal(m,rng,estimate=direct_count if decorated else None)
        bit = score(None,name,"thermal")
        assert measured[bit]
        if i<2:
            score(bit,repair(reader,m,name),"aligned")
            if measured[1-bit]:
                selected = next(s for s in assignments(quotient.graph)
                                if quotient.marked(s)==(bit^1^m.inverted))
                score(1-bit,m.lift(quotient.lift(selected),rng),"other sector")


if __name__=="__main__":
    compare(bool(int(argv[1])))
