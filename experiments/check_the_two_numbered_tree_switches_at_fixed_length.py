"""Check both designated trees as actual received contacts, keeping the same signed file."""

from fractions import Fraction as F
from random import Random
import sys

import networkx as nx

from check_the_signed_partner_oracle_on_both_prism_layouts import (
    WORDS, COLD_CELL, NamedParityFiber, NumberedCyclicSAT, ParityReference, dependence,
    grid_weight, independent_set_print, logical_bins, partners, physical_pins,
    stream_digest, triangle_rich_cubic, zero_targets,
)
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import (
    calibration_count, counts,
)
from identical_root_vacancies_at_the_measured_prism_marker import Palette, spine


def check(decorated):
    palette = Palette(2,small=True)
    rich,_ = triangle_rich_cubic(palette.base.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=372014+decorated)
    pins = physical_pins(case,case.frame(0,Random(230)))
    answers = [palette.packet(bits).physical(case) for bits in WORDS]
    pair, = set(p for _,p in answers)
    flips = zero_targets(answers[0][0],answers[-1][0])
    assert flips.isdisjoint(pins) and flips.isdisjoint(pair)
    rows = [tuple(((a,b),d^(a in flips)^(b in flips)) for (a,b),d in eq) for eq,_ in answers]
    for eq in rows:
        assert len(eq)==5219 and all(not d for _,d in eq)
    assert list(map(len,dependence([dict(enumerate(eq)) for eq in rows])))==[90,90]
    assert list(map(len,dependence([partners(eq) for eq in rows])))==[180,180]
    print("wired",decorated,len(flips),pair,flush=True)
    printed = [tuple(-v if abs(v) in flips else v for v in row) for row in case.native.printed]
    del case
    print("clauses",len(printed),stream_digest(printed),flush=True)
    reader = NumberedCyclicSAT(printed)
    weight = grid_weight(COLD_CELL)**(2*len(rich)+31)
    for bits,eq in zip(WORDS,rows,strict=True):
        model = ParityReference(reader,pins,eq,weight=weight)
        assert len(model.shores)==2
        one = NamedParityFiber(reader.native,model.ref,eq+(((pair[0],),0),))
        assert one.logical==model.fiber.logical and 2*one.lift_count==model.fiber.lift_count
        zero = NamedParityFiber(reader.native,model.ref,eq+((pair,0),))
        (_,mask,b), = set(zero.logical)-set(model.fiber.logical)
        actual = {}
        for sh,(marks,c,_) in zip(model.shores,model.inspect(pair,price=False),strict=True):
            n = len(sh.graph)
            assert n in (28,32) and len(marks)==2 and not c
            expected = spine(bits,True)[0] if n==28 else palette.back
            assert nx.is_tree(sh.graph) and sh.constant==palette.base.common==243
            nx.set_node_attributes(expected,{v:int(v in (0,1)) for v in expected},"marker")
            g = sh.graph.copy()
            nx.set_node_attributes(g,{v:int(v in marks) for v in g},"marker")
            assert nx.vf2pp_is_isomorphic(g,expected,node_label="marker")
            x,y = logical_bins(model.law,sh.old,model.fiber.logical,mask,b)
            if n==28:
                scale = 8**(2-sum(bits))*9**sum(bits)
                def mass(i):
                    return scale*(858*counts(1,1)[i]+374*counts(1,1,True)[i])
            else:
                def mass(i):
                    return calibration_count(28,1,odd=i)
            assert (x+y,y) == (243*mass(0),243*mass(1))
            actual[n] = x,y
        rate = F(sum(y for x,y in actual.values()),sum(x+y for x,y in actual.values()))
        prior = model.probability(pair)
        assert abs(prior-rate)+model.law.q*model.fiber.logical_count<F(1,4)
        print("verified",decorated,bits,actual,rate,prior,flush=True)


if __name__=="__main__":
    for layout in sys.argv[1:] or ("bare","decorated"):
        if layout not in ("bare","decorated"):
            raise ValueError(layout)
        check(layout=="decorated")
