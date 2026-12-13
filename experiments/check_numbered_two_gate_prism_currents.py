"""Count a shared exact-one port and its centered observables from the received signed names."""

from fractions import Fraction
from itertools import combinations, product, permutations
from random import Random
import sys

from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_two_unmeasured_names_in_a_guarded_sat_prism import sector_count, spins
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import ReceivedMatchingReference
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from two_unmeasured_sat_names_in_a_parsimonious_prism import (
    ComparedPrismReference, GuardedExactOne, compile_exact_one_prism,
)


def probes(case, sign):
    jobs = [compile_exact_one_prism(GuardedExactOne(5, ((1,2,5), (3,4,-5 if sign else 5)), i), 6)
            for i in range(1,6)]
    reads = [job.physical(case) for job in jobs]
    base = reads[0][0][:-14]
    assert all(obs[:-14] == base for obs,_ in reads)
    observed = base + tuple(row for obs,_ in reads for row in obs[-14:])
    pairs = tuple(tuple(probe) for _,probe in reads)
    assert len({v for pair in pairs for v in pair}) == 10
    assert len({v for pair,_ in observed for v in pair}) == 2*len(observed)
    assert {v for pair,_ in observed for v in pair}.isdisjoint(v for pair in pairs for v in pair)
    return jobs[0],observed,pairs


def test_products(probability):
    # Use the empty product as a sixth reference. Each flip is common to all uses of its port.
    worst = []
    for flips in product((0,1),repeat=5):
        gauge = (*flips,0)
        def active(i,j):
            p = probability[tuple(sorted((i,j)))]
            return 1-p if gauge[i]^gauge[j] else p
        worst.append(max(active(i,k)*active(j,k)-active(i,j) for i,j,k in permutations(range(6),3)))
    return min(worst)


def ground_pairs(reader, model, observed, taps, sign):
    def count(equations):
        fiber = NamedParityFiber(reader.native,model.ref,equations)
        return sector_count(model,fiber),fiber.lift_count

    probability = {}
    for i,j in combinations(range(6),2):
        extended = observed
        probe = taps[i]
        if j != 5:
            extended += (((taps[i][0],taps[j][0]),0),)
            probe = (taps[i][1],taps[j][1])
            n,lifts = count(extended)
            assert n == model.g and 2*lifts == model.fiber.lift_count
        cells = {}
        for a,b in product((0,1),repeat=2):
            n,lifts = count(extended+(((probe[0],),a),((probe[1],),b)))
            assert lifts*(4 if j != 5 else 2) == model.fiber.lift_count
            cells[a,b] = n
        assert cells[0,0] == cells[1,1] and cells[0,1] == cells[1,0]
        assert cells[0,0]+cells[0,1] == model.g
        probability[i,j] = Fraction(cells[0,0],model.g)
    assert test_products(probability) == (Fraction(2,25),Fraction(1,8))[sign]
    return probability


def received(decorated):
    job = compile_exact_one_prism(GuardedExactOne(5,((1,2,5),(3,4,5)),1),6)
    rich,_ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(64571)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    settings = [probes(case,sign) for sign in range(2)]
    first,second = [x[1] for x in settings]
    assert [pair for pair,_ in first] == [pair for pair,_ in second]
    assert sum(a != b for a,b in zip(first,second,strict=True)) == 1
    assert settings[0][2] == settings[1][2]
    digest = stream_digest(case.native.printed)
    assert digest == ("6092c91dfb0d58d523a62a9e2038f83726ecf3b6e5406ed28ce114e5ebbddd05",
                      "02038d657410f4d27c42d4182762ce9bbf1e29753864398fabe41b541023e465")[decorated]
    print("input",decorated,len(case.native.printed),digest,
          len(first),settings[0][2],flush=True)
    for sign,(job,observed,taps) in enumerate(settings):
        model = ComparedPrismReference(reader,pins,observed,weight=weight)
        assert model.law.N == 228 and model.floor == -96 and repeats == 487
        assert model.g == job.ground_factor*(5-sign) == 23328*(5-sign)
        assert (len(model.fiber.logical),len(model.fiber.lanes)) == (13,447)
        assert model.fiber.lift_count == 1 << (29*len(rich)-len(observed)+len(model.fiber.logical))
        assert (1 << model.law.N)*model.law.q < Fraction(1,1 << 3181)
        probability = ground_pairs(reader,model,observed,taps,sign)
        words = []
        for state in product((0,1),repeat=5):
            fiber = NamedParityFiber(reader.native,model.ref,observed+tuple(zip(taps,state,strict=True)))
            count = sector_count(model,fiber)
            a,b,c,d,x = state
            assert count == job.ground_factor*int(a+b+x == 1 and c+d+(x^sign) == 1)
            if count:
                words.append(state+(0,))
        assert all(p == Fraction(sum(w[i]==w[j] for w in words),5-sign)
                   for (i,j),p in probability.items())
        try:
            ReceivedMatchingReference(reader,pins,observed,weight=weight)
        except ValueError as exc:
            matching = str(exc)
        else:
            matching = "accepted"
        print("signed count",decorated,sign,model.g,model.minima.weights,
              "lifts, rank, naming, widths",model.fiber.lift_count.bit_length()-1,
              len(model.fiber.logical),len(model.fiber.lanes),[s.width for s in model.minima.shores],
              "GKS gap",test_products(probability),"matching",matching,flush=True)
        sampled = model.draw(Random(96051+sign))
        assert model.law.energy(spins(model,sampled)) == model.floor
        repair = MeasuredNativeRepair(reader,pins,observed)
        held = repair.repair(sampled).word
        physical,pivots,clauses,costs = score_pair(reader,case,pins,observed,repeats,(sampled,held),repair)
        values = [tuple(w[u]^w[v] for u,v in taps) for w in physical]
        assert values[0] == values[1]
        assert all(z+(0,) in words for z in values)
        print("native",decorated,sign,pivots,clauses,costs,values,flush=True)


if __name__ == "__main__":
    for mode in sys.argv[1:] or ("bare","decorated"):
        if mode not in ("bare","decorated"):
            raise ValueError(mode)
        received(mode == "decorated")
