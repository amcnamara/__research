"""Read the four actual ordered observation lists and both exposure directions."""

from fractions import Fraction as F
from itertools import product
from random import Random
import sys

import networkx as nx

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import (
    independent_set_print, physical_pins, triangle_rich_cubic,
)
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_one_edge_in_both_degree_six_prism_shores import logical_bins
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from individually_addressed_seams_in_the_two_lane_prism import triangle_control, zero_targets
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from parity_of_correlated_occupations_on_a_numbered_prism import ParityReference


WORDS = list(product(range(2), repeat=2))


def partners(rows):
    out = {}
    for i,((a,b),d) in enumerate(rows):
        assert a!=b and a not in out and b not in out
        out[a],out[b] = (b,d,i),(a,d,i)
    return out


def dependence(tables):
    assert all(set(table)==set(tables[0]) for table in tables)
    masks = [set(),set()]
    for address in tables[0]:
        x,y,z,t = [table[address] for table in tables]
        if x==y and z==t:
            if x!=z:
                masks[0].add(address)
        else:
            assert x==z and y==t
            masks[1].add(address)
    return masks


def raw(decorated):
    w,g,h,changes = triangle_control()
    rich,_ = triangle_rich_cubic(w.base.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=16228+decorated)
    pins = physical_pins(case,case.frame(0,Random(274)))
    rows = []
    for b in WORDS:
        eq,p = w.packet(b).physical(case)
        if not rows:
            pair = p
        assert p==pair
        rows.append(eq)
    fixed = zero_targets(rows[0],rows[-1])
    assert not fixed.intersection(pair) and not fixed.intersection(pins)
    changed = [tuple(((a,b),d^(a in fixed)^(b in fixed)) for (a,b),d in eq) for eq in rows]
    for tables in (rows,changed):
        m1 = dependence([dict(enumerate(eq)) for eq in tables])
        m2 = dependence([partners(eq) for eq in tables])
        assert list(map(len,m1))==[60,60] and list(map(len,m2))==[120,120]
    assert all(not d for eq in changed for _,d in eq)
    print("local",decorated,pair,len(rows[0]),len(fixed),sorted(m1[0])[:2],
          [sum(d for _,d in eq) for eq in rows],flush=True)
    # One sign change for the whole family, performed on all displayed occurrences.
    printed = [tuple(-v if abs(v) in fixed else v for v in row) for row in case.native.printed]
    print("displayed",len(printed),stream_digest(printed),flush=True)
    reader = NumberedCyclicSAT(printed)
    weight = grid_weight(COLD_CELL)**(2*len(rich)+31)
    rates = []
    for bits,eq in zip(WORDS,changed,strict=True):
        model = ParityReference(reader,pins,eq,weight=weight)
        assert len(model.shores)==2
        one = NamedParityFiber(reader.native,model.ref,eq+(((pair[0],),0),))
        assert one.logical==model.fiber.logical and 2*one.lift_count==model.fiber.lift_count
        zero = NamedParityFiber(reader.native,model.ref,eq+((pair,0),))
        (_,mask,b), = set(zero.logical)-set(model.fiber.logical)
        front = g.copy()
        for flag,ops in zip(bits,changes,strict=True):
            if flag:
                for (a,c),(d,e) in ops:
                    front.remove_edges_from([(a,c),(d,e)])
                    front.add_edges_from([(a,e),(d,c)])
        bins = []
        for sh,(marks,offset,_) in zip(model.shores,model.inspect(pair,price=False),strict=True):
            assert not offset and len(marks)==2 and sh.graph.has_edge(*marks)
            expected = front if sh.graph.number_of_edges()==front.number_of_edges() else h
            def marked(graph,pair):
                graph = graph.copy()
                nx.set_node_attributes(graph,{v:int(v in pair) for v in graph},'tap')
                return graph
            assert nx.vf2pp_is_isomorphic(marked(sh.graph,marks),marked(expected,(0,1)),node_label='tap')
            assert sh.constant == w.base.common == 27
            p,q = logical_bins(model.law,sh.old,model.fiber.logical,mask,b)
            counts = [0,0]
            for x in range(1<<len(expected)):
                if not any(x>>i & x>>j & 1 for i,j in expected.edges):
                    counts[int(bool(x&3))]+=27
            assert (p,q) == tuple(counts)
            bins.append((p,q))
        result = F(sum(q for p,q in bins),sum(p+q for p,q in bins))
        assert abs(result-model.probability(pair))+model.law.q*model.fiber.logical_count<F(1,4)
        print("recovered",bits,sorted(bins),result,flush=True)
        rates.append(result)
    assert rates[0]==rates[3]!=rates[1]==rates[2]


if __name__=="__main__":
    for label in sys.argv[1:] or ("bare","decorated"):
        if label not in ("bare","decorated"):
            raise ValueError(label)
        raw(label=="decorated")
