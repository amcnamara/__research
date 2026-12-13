"""Only unobserved pairs are read. The print and all measurements stay fixed across thresholds."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from random import Random
import sys

import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import OpposedReference
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_opposed_centers_on_growing_prism_graphs import single
from degree_one_calibrators_for_a_signed_prism_vacancy_census import independent_majority
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print,triangle_rich_cubic
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


@dataclass
class PairCensus:
    printed: object
    pins: dict
    observations: tuple
    targets: tuple
    endpoints: tuple
    alternative: tuple

    def taps(self,j):
        if not 0<=j<=len(self.endpoints):
            raise ValueError("bad calibration index")
        return self.targets+tuple(options[int(i<j)] for i,options in enumerate(self.endpoints))


def build(graph,vertex,k,decorated=False,seed=15919,packed=False,alternate=None):
    """Default materializes registered multiplicities for the partition_from_endpoints callback."""
    if (k<1 or vertex not in graph or graph.is_directed() or graph.is_multigraph()
            or nx.number_of_selfloops(graph) or any(d>6 for _,d in graph.degree())):
        raise ValueError("positive copies and a marked simple graph of maximum degree six required")
    index=list(graph).index(vertex)
    g=nx.convert_node_labels_to_integers(graph)
    union=nx.disjoint_union_all([g]*k+[nx.path_graph(2)]*(3*k+1))
    job=single(union)
    rich,_=triangle_rich_cubic(job.prism)
    case=independent_set_print(rich,decorated,repeats=1 if packed else None,seed=seed+decorated)
    pins=physical_pins(case,case.frame(0,Random(9553)))
    pairs=list(physical_port_equations(case,job.checks))
    names=job.decoder(case)

    def expose(i,vacant):
        sites,offset=names[i]
        assert len(sites)==30
        pairs.extend(((sites[j],sites[j+1]),(offset^vacant) if j==0 else 0) for j in range(0,28,2))
        return sites[-2:]

    targets=tuple(expose(i*len(g)+index,1) for i in range(k))
    alternative=()
    if alternate is not None:
        if alternate not in graph or alternate==vertex:
            raise ValueError("a different target is required")
        alt=list(graph).index(alternate)
        alternative=tuple(expose(i*len(g)+alt,1) for i in range(k))
    first=k*len(g)
    alternatives=tuple((expose(v,0),expose(v+1,1)) for v in range(first,len(union),2))
    offered=targets+alternative+tuple(p for a,b in alternatives for p in (a,b))
    complete=tuple(p for p,t in pairs)+offered
    assert len(set(v for p in complete for v in p))==2*len(complete)
    assert all(pins.keys().isdisjoint(p) for p in complete)
    return PairCensus(case.native.printed,pins,tuple(pairs),targets,alternatives,alternative)


def physical(decorated):
    from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
    from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
    from check_registered_cyclic_planar_sat_words import checked_repeated_words
    from check_two_unmeasured_names_in_a_guarded_sat_prism import spins
    from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
    from included_rows_at_one_common_sat_temperature import grid_weight
    from repairing_measured_named_planar_sat_words import MeasuredNativeRepair

    program=build(nx.star_graph(2),0,1,decorated,packed=True,alternate=1)
    digest=stream_digest(program.printed)
    print("unsigned pairs",decorated,digest,len(program.observations),flush=True)
    assert digest==("2dd1f5238e0a62fd20e40e040af315423b350b58d9546db0b57680c0c027efa5",
                    "f8a48dbe38bdb30d1b251d3ee96499a79bad73914b5e0462361f3d3f51b1b556")[decorated]
    reader=NumberedCyclicSAT(program.printed)
    pins=program.pins
    pairs=program.observations
    repeats=639
    model=OpposedReference(reader,pins,pairs,weight=grid_weight(COLD_CELL)**repeats)
    shore,=model.shores
    assert shore.activity==(1,)*11 and shore.constant==64
    assert nx.is_isomorphic(shore.graph,nx.disjoint_union_all([nx.star_graph(2)]+[nx.path_graph(2)]*4))
    law=model.law
    assert law.N==304
    total=ThreeFillShore(law,shore.old,model.fiber.logical).count
    assert total==64*5*3**4
    extra={}
    offered=program.targets+program.alternative+tuple(p for e in program.endpoints for p in e)
    for pair in offered:
        for b in (0,1):
            new=NamedParityFiber(reader.native,model.ref,pairs+((pair,b),))
            eq,=set(new.logical)-set(model.fiber.logical)
            assert len(new.logical)==len(model.fiber.logical)+1
            assert new.lift_count==model.fiber.lift_count
            extra[pair,b]=eq
    for side in (0,1):
        partial=NamedParityFiber(reader.native,model.ref,pairs+tuple(((p[side],),0) for p in offered))
        assert partial.logical==model.fiber.logical and partial.lift_count<<len(offered)==model.fiber.lift_count
    fractions=[]
    probes=[program.alternative+program.taps(0)[1:]]+[program.taps(j) for j in range(5)]
    for i,taps in enumerate(probes):
        j=max(0,i-1)
        expected=independent_majority([F(4 if i else 3,5)]+[F(2,3)]*j+[F(1,3)]*(4-j))
        masses={}
        for values in product((0,1),repeat=5):
            rows=model.fiber.logical+tuple(extra[p,b] for p,b in zip(taps,values,strict=True))
            masses[values]=ThreeFillShore(law,shore.old,rows).count
        assert sum(masses.values())==total
        actual=F(sum(m for bits,m in masses.items() if sum(bits)>=3),total)
        assert actual==expected
        fractions.append(actual)
    print("logical count, log2 lifts, rates",total,model.fiber.lift_count.bit_length()-1,
          list(map(str,fractions)),flush=True)
    assert fractions[-1]-fractions[0]-F(2,total)>F(1,2)
    repair=MeasuredNativeRepair(reader,pins,pairs)
    words=[]
    prices=[]
    for seed in (4510,7770):
        named=model.draw(Random(seed),epsilon=F(1,64))
        assert law.energy(spins(model,named))==law.floor
        price,word=reader.native.complete(named)
        assert all(word[v]==b for v,b in pins.items())
        assert all(word[u]^word[v]==b for (u,v),b in pairs)
        assert literal_loss(program.printed,word,set(word))==price
        bits=tuple(int(sum(word[u]^word[v] for u,v in taps)>=3) for taps in probes)
        a,b,c=repair.prices.prices(named).actual
        words.append(word)
        prices.append(repeats*(a+b)+c)
        print("one complete word",price,bits,flush=True)
    p,n,clauses,costs=checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert list(costs)==prices
    print("all repeated copies",decorated,p,n,clauses,costs,flush=True)


if __name__=="__main__":
    for arg in sys.argv[1:] or ("bare","decorated"):
        if arg not in ("bare","decorated"):
            raise ValueError(arg)
        physical(arg=="decorated")
