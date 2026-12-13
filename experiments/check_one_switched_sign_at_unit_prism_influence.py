"""Original two-name check on six hubs with all influence rows exactly one."""

from fractions import Fraction
from itertools import combinations
from random import Random

import networkx as nx

from branching_syndrome_tables_on_the_measured_sat_prism import BranchReference
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_shore_syndrome_intersections_on_numbered_sat_prisms import observed
from check_signed_cubic_indicator_recovery import numbered_carrier
from check_unit_rows_on_signed_prism_incidence_stars import marginal_mass
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import CutWork
from four_valent_hubs_in_signed_prism_cut_laws import SignedHubReference
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from information_bases_on_surviving_measured_prism_shores import PackedPrismReference
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from permutation_sweeps_at_unit_prism_influence import SignedSweepReference,sweep
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from shore_syndrome_intersections_on_numbered_sat_prisms import ShoreCounts


def compact(reverse=False):
    triples = [(5,i,(i+1)%5) for i in range(5)]+[(i,(i+1)%5,(i+3)%5) for i in range(5)]
    edges = [(i,6+j) for j,t in enumerate(triples) for i in t]
    assert nx.node_connectivity(nx.Graph(edges))==3
    labels = {e:j for j,e in enumerate(edges)}
    bad = {3*i+2 for i in range(5,10)}
    rows = []
    for a,b in combinations(range(6),2):
        ids = [k for j,t in enumerate(triples) if a in t and b in t
               for k in (labels[(a,6+j)],labels[(b,6+j)])]
        assert len(ids)==4 and len(set(ids)&bad)%2==0
        rows.append(tuple(ids))
    rows.pop()
    ids = []
    for a,b in ((5,0),(0,2),(2,5)):
        j = next(j for j,t in enumerate(triples) if a in t and b in t)
        ids.extend((labels[(a,6+j)],labels[(b,6+j)]))
    assert len(set(ids))==6 and len(set(ids)&bad)%2
    rows.append(tuple(ids))
    a,b = bad,set()
    if reverse:
        a,b = b,a
    return numbered_carrier((edges,rows,a),(edges,rows,b),1,2297,degrees_expected=(3,5))


def audit(layout):
    jobs = [compact(r) for r in (False,True)]
    rich,_ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich,layout,repeats=1,seed=5919+layout)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(5583)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    print("layout, one-layer rows, digest, R",layout,len(case.native.printed),
          stream_digest(case.native.printed),repeats,flush=True)
    old = None
    for i,job in enumerate(jobs):
        obs,query = observed(case,job.rows,job.probe,0)
        if old is not None:
            a,q = old
            assert q==query and [e for e,s in a]==[e for e,s in obs]
            assert sum(x!=y for x,y in zip(a,obs,strict=True))==1
        old = obs,query
        model = SignedSweepReference(reader,pins,obs,weight=weight)
        assert model.core is None
        expect_error(lambda:SignedHubReference(reader,pins,obs,weight=weight),"both ends")
        assert model._checked_tap(query)
        masses = []
        for s in model.shores:
            assert len(s.low)==10 and s.h==15
            full = sweep(s.vertices,s.low,s.factors)
            assert len(full.rules)==6 and all(len(row[0])==5 and row[3]==1 for row in full.rules.values())
            z = marginal_mass(s,s.factors,full)
            mass = sum(s.scale>>s.loss(x) for x in range(1<<s.h))
            assert z*s.scale==mass<<31
            masses.append(mass)
        branch = BranchReference(reader,pins,obs,weight=weight,width_limit=16)
        packed = PackedPrismReference(reader,pins,obs,weight=weight)
        assert branch.g==sum(masses)
        p,(lo,hi) = branch.measured_pair(query)
        assert p==(Fraction(64,313),Fraction(83,275))[i] and hi-lo<Fraction(1,1<<2000)
        for j in range(4):
            extra = (((query[0],),j>>1),((query[1],),j&1))
            fixed = NamedParityFiber(model.native,model.ref,obs+extra)
            tab = ShoreCounts(model.law,fixed,16)
            expected = (p if j in (1,2) else 1-p)/2
            assert Fraction(tab.count*fixed.lift_count,branch.g*branch.fiber.lift_count)==expected
        w = CutWork()
        seed = 37550+2*i+layout
        exterior = model.draw(Random(seed),work=w)
        xy = model.draw_pair(query,Random(seed))
        named = original_bits(reader,exterior)
        assert tuple(named[v] for v in query)==xy
        assert w.rounds and not w.shared
        cost,out = reader.native.complete(exterior)
        assert all(out[n]==bit for n,bit in pins.items())
        assert all(out[u]^out[v]==bit for (u,v),bit in obs)
        assert tuple(out[v] for v in query)==xy
        assert literal_loss(case.native.printed,out,set(out))==cost
        print("reverse, pairs, names, masses, XOR, packed, sample, one-layer loss, work",
              i,len(obs),query,sorted(masses),p,float(packed.bound),xy,cost,w,flush=True)


if __name__=="__main__":
    for decorated in (False,True):
        audit(decorated)
