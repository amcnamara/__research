"""Literal comparisons for the common-label matching constructor and its fault prices."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import gc
import sys

import networkx as nx

from affine_component_profiles_for_three_shore_sat_matchings import component_matching
from check_affine_component_profiles_on_signed_sat_matchings import linked_cells
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
from check_three_local_profiles_on_signed_cubic_coloring_instances import from_layers
from check_unconditioned_three_occurrence_native_sources import transformed
from common_matchings_in_misaligned_cubic_sat_layers import (
    balanced_residual, common_layer_matching, common_shore, prices, repeated_layers, vertex_stars,
)
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import matching_image
from inverting_the_fifteen_copy_fixed_phase_matching_print import low_loss_word
from reading_mixed_matching_sat_by_the_total_shore_size import counted_selection
from recovering_three_colored_cubic_graphs_from_sat_matching_profiles import (
    Choice, cheapest_layer_choices, edge_coloring_matching, graph_copies, layer_matching_candidate,
    round_private_choices,
)
from three_shore_sat_matching_by_independent_color_parities import select_on_chart


PERMUTATIONS = [(6,3,2,4,8,1,0,5,7), (8,4,7,2,5,6,3,1,0)]


def small_layers(no):
    pairs = list(nx.complete_bipartite_graph(3,3).edges())
    return [pairs, pairs, [pairs[i] for i in PERMUTATIONS[no]]]


def measure(triples, q, selected):
    counts = [Counter(triples[e][s] for e in selected) for s in range(3)]
    bad = [abs(shore[v]-1) for shore in counts for v in range(q)]
    return sum(bool(d) for d in bad), sum(bad)


def fixed_subset_checks():
    # The three public choices per label are independent of the proof's residual algorithm.
    rng = Random(34683)
    for no in (False, True):
        layers = small_layers(no)
        q, triples = from_layers(layers)
        copies = repeated_layers(triples,0,1)
        direct = defaultdict(list)
        for colors in product(range(3), repeat=9):
            pick = {e for name,c in enumerate(colors) for e in copies[c][name].lift}
            direct[frozenset(i for i,c in enumerate(colors) if c == 2)].append(measure(triples,q,pick))
        assert len(direct) == 512 and common_shore(copies[0],copies[2]) is None
        for blue, scores in direct.items():
            value = prices(copies[0],copies[2],blue)
            assert value == tuple(map(min, zip(*scores,strict=True)))
            a,b = balanced_residual(copies[0],blue)
            picked = {e for copy, labels in zip(copies,(a,b,blue),strict=True)
                      for label in labels for e in copy[label].lift}
            assert measure(triples,q,picked) == value
        common = [blue for blue, vals in direct.items() if (0,0) in vals]
        assert len(common) == int(not no)
        assert min(p for scores in direct.values() for p in scores) == (2*no,2*no)
        record = []
        out = common_layer_matching(q,triples,allow_weak=True,record=record)
        assert out.status == ("minimum deviation" if no else "perfect")
        assert measure(triples,q,out.selection) == (2*no,2*no)
        if no:
            assert common_layer_matching(q,triples).status == "infeasible"
        for _ in range(128):
            chosen = {i for i in range(len(triples)) if rng.getrandbits(1)}
            fixed = round_private_choices(triples,[copies],2,chosen)
            before, after = measure(triples,q,chosen), measure(triples,q,fixed)
            assert all(a <= b for a,b in zip(after,before,strict=True))
    print("39,366 independent three-layer partitions, 1,024 fixed-blue optima, 256 arbitrary repairs",flush=True)


def shore_checks():
    rng = Random(50399)
    pairs = small_layers(False)[0]
    def copy(edges):
        return {i:Choice(tuple(edge), frozenset()) for i,edge in enumerate(edges)}
    a = copy(pairs)
    yes = no = partial = 0
    for _ in range(240):
        order = rng.sample(range(9),9)
        if _ % 3 == 0:
            order = [3*j+k for j in range(3) for k in rng.sample(range(3),3)]
        other = copy([pairs[i] for i in order])
        stars = set(vertex_stars(a).values()) & set(vertex_stars(other).values())
        genuine = [r for r in combinations(stars,3) if len(set.union(set(),*r)) == 9]
        result = common_shore(a,other)
        assert bool(genuine) == (result is not None)
        if result is None:
            no += 1
            partial += bool(stars)
            continue
        yes += 1
        labels, rows = result
        for chosen in combinations(range(9),3):
            is_match = all(len({v for i in chosen for v in layer[i].ends}) == 6 for layer in (a,other))
            assert is_match == all(len({rows[i][s] for i in chosen}) == 3 for s in range(3))
        assert labels == list(range(9))
    assert partial and yes and no
    # A pair of endpoints sharing all three labels has two interchangeable vertex names.
    single = copy([(51,73)]*3)
    labels, rows = common_shore(single,single)
    assert labels == [0,1,2] and rows == [(0,0,0)]*3
    print("240 common-shore decisions, true / false / nonempty partial",yes,no,partial,flush=True)


def growing():
    for k in (3,4,8,24,36):
        n, old = linked_cells(k)
        a = [(y,n+z) for x,y,z in old]
        b = [(y,n+x) for x,y,z in old]
        q, rows = from_layers([a,a,b])
        assert graph_copies(rows,0,1,require_alignment=False) is None
        copies = repeated_layers(rows,0,1)
        granted = cheapest_layer_choices(copies)
        record = []
        current = common_layer_matching(q,rows,record=record)
        assert current.status == "perfect" and measure(rows,q,current.selection) == (0,0)
        assert record == [(27*k, True, "shared shore", (0,0))]
        print("connected cells, named triples, granted best-18 deviation and new deviation",
              k,len(rows),granted[0],0,flush=True)


def physical(no):
    q, triples = from_layers(small_layers(no))
    rows, old_names = regularize_five(matching_image((tuple(range(q)),)*3,triples).rows())
    del old_names
    rows, naming = transformed(rows,Random(965004 if no else 965003))
    del naming
    chart, _, old_bits, old_cost = low_loss_word(rows)
    assert len(rows) == 4604850
    gauge_bits = {v:1-b for v,b in chart.gauge.items()}
    prior_count = {}
    assert counted_selection(chart.scopes,chart.shores,record=prior_count) is None
    assert prior_count["slack"] == 18
    fallback = []
    for solver in (None,component_matching,edge_coloring_matching):
        out, returned = select_on_chart(chart,**({"solver":solver} if solver else {}))
        assert returned is None
        fallback.append(out.status)
    pair, choice = select_on_chart(chart,solver=layer_matching_candidate,require_perfect=False)
    assert pair.trials == 18
    previous, old18 = chart.extend(choice)
    record = []
    def current(n, ts):
        return common_layer_matching(n,ts,allow_weak=True,record=record)
    out, choice = select_on_chart(chart,solver=current,require_perfect=False)
    bits, cost = chart.extend(choice)
    assert out.status == ("minimum deviation" if no else "perfect") and cost == 60*no
    assert record == [(9,False,"subsets",(2*no,2*no))]
    if not no:
        assert (old_cost, old18) == (990,120)
    print("received file",no,len(rows),fallback,"greedy, best-18, common and majority losses",
          old_cost,old18,cost,36450,flush=True)
    for name, word, expected in (("majority",gauge_bits,36450),("greedy",old_bits,old_cost),
                                 ("best 18",previous,old18),("common",bits,cost)):
        assert boolean_score(rows,word) == expected
        for decorated in (False,True):
            receipt = complete_native(rows,word,decorated)
            assert receipt[2] == expected
            print("native",no,name,decorated,receipt,flush=True)


if __name__ == "__main__":
    parts = sys.argv[1:] or ["finite","yes","no"]
    if "finite" in parts:
        fixed_subset_checks()
        shore_checks()
        growing()
    for name in ("yes","no"):
        if name in parts:
            gc.collect()
            gc.disable()
            try:
                physical(name == "no")
            finally:
                gc.enable()
