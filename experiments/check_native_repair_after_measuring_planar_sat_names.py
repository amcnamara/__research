"""Compare measured repairs, the older aligned section and the frozen conditional draws."""

from random import Random
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds, partial_field
from check_named_parities_at_the_mixed_planar_sat_ring import evidence_for
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from conditioned_cyclic_planar_sat_spin_words import ConditionalCyclicReference
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from synthesizing_pauli_clause_updates import parity


def preserved(ref, x, y):
    return (x^y)&ref.pinned == 0 and all(not parity((x^y)&ref.bundles[g]) for g in ref.pivots)


def original(decorated):
    graph = joined_diamonds(3)
    rich,_ = triangle_rich_cubic(graph)
    case = independent_set_print(rich,decorated,repeats=1,seed=753900+decorated)
    field = partial_field(graph,set(range(4)),seam=37)
    pins = physical_pins(case,case.frame(field,Random(51273)))
    receiver = NumberedCyclicSAT(case.native.printed)
    evidence = evidence_for(case)
    R = 2*len(rich)+31
    cold = ConditionalCyclicReference(receiver,pins,evidence,weight=grid_weight(COLD_CELL)**R)
    first = cold.logical_draw(Random(82519))
    gap,which = min((cold.law.energy(first^(1<<v))-cold.floor,v) for v in range(cold.law.N)
                    if not cold.fiber.columns[v] and cold.law.energy(first^(1<<v)) > cold.floor)
    assert gap == 1
    solver = MeasuredNativeRepair(receiver,pins,evidence)
    assert solver.complementary_inventory()
    repaired = []
    rows = []
    expected = []
    check = lambda word: all(parity(word & row) == b for row,b in solver.fiber.checks)
    prior_costs = [(1109889,1100636),(1076711,1155118)][int(decorated)]
    for j,spin in enumerate((first,first^(1<<which))):
        source = cold.fiber.lift(spin,Random(80061+j))
        a,b,c = solver.prices.prices(source).actual
        assert R*(a+b)+c == prior_costs[j]
        old = solver.prices.section(source)
        result = solver.repair(source)
        assert preserved(cold.ref,source,result.word) and check(result.word)
        assert old == result.aligned and (old^result.word).bit_count() == 2
        costs = solver.prices.prices(result.word).actual
        assert all(x <= y for x,y in zip(costs,result.certificate,strict=True))
        assert len(result.flipped) <= result.rank == 2
        predicted = R*sum(costs[:2])+costs[2]
        expected.append(predicted)
        cost,word = receiver.native.complete(result.word)
        assert cost == sum(costs) == literal_loss(case.native.printed,word,set(word))
        assert all(word[site]==bit for site,bit in pins.items())
        assert all(sum(word[v] for v in names)%2 == bit for names,bit in evidence)
        repaired.append(word)
        rows.append((prior_costs[j],check(old),cost,predicted,len(result.flipped)))
    P,_,clauses,scores=checked_repeated_words(receiver.native,receiver.fibers.pinned,R,repaired)
    assert P == 389310 and scores == tuple(expected)
    print("numbered layout, raw clauses per registered word, source/old-feasible/repaired short/full/edits",
          decorated,clauses,rows,flush=True)


if __name__ == "__main__":
    for layout in (False,True):
        original(layout)
