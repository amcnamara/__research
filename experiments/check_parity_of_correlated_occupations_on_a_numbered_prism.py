"""Check one requested XOR on the same signed clauses with different measured graphs."""

from fractions import Fraction as F
from itertools import product
from random import Random
import sys

import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import OpposedReference
from bipartite_counts_from_two_ground_shores_of_a_measured_prism import comparison
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_opposed_centers_on_growing_prism_graphs import single
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from parity_of_correlated_occupations_on_a_numbered_prism import ParityReference
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print,triangle_rich_cubic
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


def expose(case,job):
    equations=list(physical_port_equations(case,job.checks))
    taps=[]
    for i,(names,offset) in enumerate(job.decoder(case)):
        target=offset^int(i==0)
        equations.extend(((names[j],names[j+1]),target if j==0 else 0) for j in range(0,28,2))
        taps.append(names[-2:])
    allnames=[x for pair in taps+[p for p,t in equations] for x in pair]
    assert len(allnames)==len(set(allnames))
    return tuple(equations),tuple(taps)


def physical(decorated):
    from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
    from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
    from check_registered_cyclic_planar_sat_words import checked_repeated_words
    from check_two_unmeasured_names_in_a_guarded_sat_prism import spins
    from repairing_measured_named_planar_sat_words import MeasuredNativeRepair

    graphs=[nx.complete_graph(4),nx.Graph([(0,1),(0,2),(1,2),(0,3),(1,3),(4,5)])]
    job=single(graphs[0])
    rich,_=triangle_rich_cubic(job.prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=15919+decorated)
    pins=physical_pins(case,case.frame(0,Random(9553)))
    printed=case.native.printed
    reader=NumberedCyclicSAT(printed)
    digest=stream_digest(printed)
    print("one signed print",decorated,digest,flush=True)
    assert digest==("2dd1f5238e0a62fd20e40e040af315423b350b58d9546db0b57680c0c027efa5",
                    "f8a48dbe38bdb30d1b251d3ee96499a79bad73914b5e0462361f3d3f51b1b556")[decorated]
    repeats=2*len(rich)+31
    assert repeats==639
    weight=grid_weight(COLD_CELL)**repeats
    words=[]
    prices=[]
    for i,g in enumerate(graphs):
        job=single(g)
        observations,taps=expose(case,job)
        model=ParityReference(reader,pins,observations,weight=weight)
        s,=model.shores
        assert nx.is_isomorphic(s.graph,g)
        assert model.probability((taps[0][1],))==F(1,2)
        assert model.probability(taps[0]*2)==0
        assert model.probability(taps[0]+taps[1]+taps[0])==model.probability(taps[1])
        counts={}
        for bits in product(range(2),repeat=len(g)):
            q=NamedParityFiber(reader.native,model.ref,observations+tuple(zip(taps,bits,strict=True)))
            counts[bits]=ThreeFillShore(model.law,s.old,q.logical).count
            truth=(1-bits[0],)+bits[1:]
            assert counts[bits]==64*int(all(not(truth[u] and truth[v]) for u,v in g.edges()))
        total=sum(counts.values())
        assert total==ThreeFillShore(model.law,s.old,model.fiber.logical).count
        lists=[(0,),(1,2),(0,1),(0,1,2),(0,1,2,3)] if not i else [(0,),(0,1),(2,3),(0,1,2),(0,4),(0,2,3),(0,1,4)]
        for indices in lists:
            query=tuple(v for j in indices for v in taps[j])
            (support,c,(lo,hi)),=model.inspect(query)
            assert len(support)==len(indices) and c==int(0 in indices)
            actual=F(sum(m for bits,m in counts.items() if sum(bits[j] for j in indices)%2),total)
            assert lo<=actual<=hi
            pred=model.probability(query)
            assert abs(pred-actual)+model.fiber.logical_count*model.law.q<F(1,4)
            print("marks",indices,"roots",sorted(support),"constant",c,"ground",actual,"forecast",pred)
        baseline=OpposedReference(reader,pins,observations,weight=weight)
        named=baseline.draw(Random(7012+i),epsilon=F(1,64))
        assert model.law.energy(spins(model,named))==model.law.floor
        price,word=reader.native.complete(named)
        assert all(word[v]==b for v,b in pins.items())
        assert all(word[u]^word[v]==b for (u,v),b in observations)
        assert literal_loss(printed,word,set(word))==price
        result=tuple(word[u]^word[v] for u,v in taps)
        assert counts[result]>0
        a,b,c=MeasuredNativeRepair(reader,pins,observations).prices.prices(named).actual
        prices.append(repeats*(a+b)+c)
        words.append(word)
        print("occupied taps with first reversed",result,"total",total,"checks",len(observations),flush=True)
    for power in (1,7):
        item=comparison(nx.complete_bipartite_graph(2,5),1,power,side=8,bounded=False)
        observations,pair=item.job.physical(case)
        model=ParityReference(reader,pins,observations,weight=weight)
        records=model.inspect(pair)
        assert len(records)==2 and {r[:2] for r in records}=={(frozenset(),b) for b in range(2)}
        masses={b:ThreeFillShore(model.law,s.old,model.fiber.logical).count
                for s,(_,b,_) in zip(model.shores,records,strict=True)}
        rate=F(masses[1],sum(masses.values()))
        assert rate==F(35,35+2**power)
        try:
            model.probability(pair)
        except ValueError as exc:
            assert "common quarter" in str(exc)
        else:
            raise AssertionError("opposite old constants accepted")
        print("two ground shores",power,rate,masses,flush=True)
    p,n,clauses,costs=checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert list(costs)==prices
    print("full clause replay",decorated,p,n,clauses,costs,flush=True)


if __name__=="__main__":
    for arg in sys.argv[1:] or ("bare","decorated"):
        if arg not in ("bare","decorated"):
            raise ValueError(arg)
        physical(arg=="decorated")
