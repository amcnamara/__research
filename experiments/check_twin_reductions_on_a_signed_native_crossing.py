"""Score a twin-free nonplanar eight-phase crossing on both incoming SAT prints."""

from itertools import combinations, product

import networkx as nx

from binary_path_measurements_at_the_original_sat_cutoff import optimize_received_width
from check_direction_basis_choices_on_original_planar_sat_words import respects
from check_growing_walls_of_connected_measured_sat_phases import open_twin_quotient
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from connected_measured_phases_on_native_planar_sat_bundles import ConnectedMeasuredPhases
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes
from exchanging_equally_measured_sites_on_a_planar_sat_word import exchanged_exterior
from local_binary_relays_in_numbered_planar_sat_bundles import LocalBinaryCut
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic


def has_order_at_most_three(graph):
    if not len(graph):
        return True
    for v in graph:
        neighbors = tuple(graph[v])
        if len(neighbors)<=3:
            smaller = graph.copy()
            smaller.add_edges_from(combinations(neighbors,2))
            smaller.remove_node(v)
            if has_order_at_most_three(smaller):
                return True
    return False


def run(decorated):
    graph,_ = triangle_rich_cubic(nx.complete_graph(4))
    native = independent_set_print(graph,decorated,repeats=1,seed=740715+decorated).native
    layout = MeasuredCoverLanes(native.printed)
    ladder = nx.cycle_graph(8)
    ladder.add_edges_from((i,i+4) for i in range(4))
    total = 0
    supports = None
    for extras in ({(0,4)},{(0,4),(2,6)}):
        signed = [(u,v,int((u,v) in extras)) for u,v in ladder.edges()]
        case = LocalBinaryCut(layout,signed,1)
        received_supports = tuple(names for names,_ in case.observations)
        if supports is not None:
            assert supports==received_supports
        supports = received_supports
        reader = ConnectedMeasuredPhases(native.printed,layout.pins,case.observations,max_arity=8)
        cut = MeasuredBankCut(reader.repair)
        interaction = nx.Graph(list(cut.interactions))
        try:
            cut.complete()
        except ValueError as err:
            assert 'cannot all be made submodular' in str(err)
        else:
            raise AssertionError("the frustrated measured cycle entered the signed cut solver")
        labels,quotient = open_twin_quotient(interaction)
        assert len(set(labels.values()))==8 and nx.is_isomorphic(ladder,quotient) and not nx.is_planar(quotient)
        assert len({frozenset({v,*quotient[v]}) for v in quotient})==8
        assert not has_order_at_most_three(quotient)
        try:
            optimize_received_width(native.printed,layout.pins,case.observations,3)
        except ValueError as err:
            assert 'exceeds' in str(err)
        else:
            raise AssertionError("the width-three reader accepted the eight-phase crossing")
        prices = []
        for bits in product((0,1),repeat=8):
            exterior = case.section(bits)
            choices = {i:int(bool((exterior^reader.base)&move)) for i,move in enumerate(reader.moves)}
            assert reader.exterior(choices)==exterior
            physical = reader.constant+sum(f.value(choices) for f in reader.factors)
            assert physical==case.image.base+2*case.image.errors(bits)
            prices.append(physical)
        exact,report = reader.exact()
        cost,old_word,width = optimize_received_width(native.printed,layout.pins,case.observations,4)
        assert cost==report['cost']==min(prices)==case.image.base+2*len(extras) and width==4
        canonical = reader.repair.repair()
        exchanged,_ = exchanged_exterior(reader.repair,canonical)
        older = [native.complete(word) for word in (canonical.word,exchanged)]
        all_words = (exact,old_word,older[0][1],older[1][1])
        assert all(respects(w,case.observations) and all(w[v]==b for v,b in layout.pins.items()) for w in all_words)
        strength = 2*len(graph)+31
        p,_,rows,scores = checked_repeated_words(native,layout.ref.pinned,strength,all_words[:2])
        _,_,other,prior = checked_repeated_words(native,layout.ref.pinned,strength,all_words[2:])
        assert scores==(strength*cost,)*2 and prior==tuple(strength*c for c,_ in older)
        assert rows==other and (16*scores[0]<45*p)==(len(extras)==1)
        print("eight-phase crossing, exceptional signs, full phase prices, host width/bag; exact and width four, "
              "canonical and exchange; original evaluations",decorated,len(extras),len(prices),
              (report['host_width'],report['lifted_bag']),scores,prior,4*rows,flush=True)
        total += 4*rows
    return total


if __name__=="__main__":
    print("total registered original word–clause evaluations",sum(run(d) for d in (False,True)))
