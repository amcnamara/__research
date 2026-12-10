"""Compare every received star's full unary fiber with literal losses on both original layouts."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

import networkx as nx

from binary_path_measurements_at_the_original_sat_cutoff import optimize_received_width
from check_direction_basis_choices_on_original_planar_sat_words import original_cost, respects
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut, received_measured_word
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes, diamond_order
from exchanging_equally_measured_sites_on_a_planar_sat_word import exchanged_exterior
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from single_site_measurements_on_planar_cubic_sat_hosts import (
    UnaryPlanarSelection, five_calibration_edges, independent_subset, ordinary_table_range, unary_threshold,
)


def signed_stars(layout):
    pos = {v:i for i,v in enumerate(layout.native.sites)}
    charges = defaultdict(lambda: ([],[]))
    groups = defaultdict(set)
    pivots = set(layout.native.checks.pivots)
    for row in layout.native.source:
        head, = (a for a in row if abs(a) in pivots)
        a,b = (t for t in row if t != head)
        i,j = pos[abs(a)],pos[abs(b)]
        charges[abs(head)][int(head < 0)].append((i,int(a < 0),j,int(b < 0)))
        groups[abs(head)].update((layout.prices.site_group[i],layout.prices.site_group[j]))
    assert all(len(banks[0])==len(banks[1])==15 for banks in charges.values())
    return [(charges[p], tuple(sorted(groups[p] & set(layout.graph)))) for p in sorted(pivots)]


def all_local_completions(model):
    layout = model.layout
    graphs = signed_stars(layout)
    n = len(layout.graph)
    copies = 2*n+31
    tests = registered_tests = 0
    endpoints = {v for e in model.edges for v in e}
    for banks, groups in graphs:
        for choices in product((0,1),repeat=len(groups)):
            selected = {v for v,y in zip(groups,choices) if y}
            x = model.section(selected)
            price = min(sum(((x>>i)&1)!=a and ((x>>j)&1)!=b for i,a,j,b in bank) for bank in banks)
            if len(groups)==2:
                u,v = groups
                expected = 2 + int(u in model.thick and v in model.thick)
                expected += int(not selected) + int(groups in model.aligned)
            elif groups:
                v, = groups
                expected = 2+int(v in model.thick)+int(v in selected)+int(v in endpoints)
            else:
                expected = 0
            assert expected == price, (groups,choices,price,expected)
            tests += 1
            registered_tests += copies if groups else 1
    # Direct truth tables count all unobserved h bits touching each of the registered pivots.
    assert registered_tests == (10*copies+3)*n
    return tests, registered_tests


def compare(model, source, expected_alpha, seed):
    layout = model.layout
    n = len(layout.graph)
    strength = 2*n+31
    pivots = (7*strength+6)*n//2
    cutoff = Fraction(45*pivots,16)
    assert all(len(sites)==1 for sites,_ in model.observations)
    assert len({sites for sites,_ in model.observations}) == 29*n
    edges = layout.graph.number_of_edges()
    assert ordinary_table_range(layout,layout.pins,model.observations)==edges
    assert ordinary_table_range(layout,layout.pins,())==15*edges
    partial = ordinary_table_range(layout,layout.pins,model.observations[::2])
    assert edges < partial < 15*edges
    solver = MeasuredNativeRepair(layout.reader,layout.pins,model.observations)
    assert solver.rank==29*n
    before = solver.repair()
    after,_ = exchanged_exterior(solver,before)
    cut = MeasuredBankCut(solver)
    assert cut.full and len(cut.moves)==n and len(cut.interactions)==3*n//2
    try:
        received_measured_word(source,layout.pins,model.observations)
    except ValueError as e:
        assert 'cannot all be made submodular' in str(e),str(e)
    else:
        raise AssertionError("an odd cycle of repulsive prices was switched to a cut")
    prev = [layout.native.complete(x) for x in (before.word,after)]
    cost,word,width = optimize_received_width(source,layout.pins,model.observations,5)
    assert width <= 5 and cost==model.base-expected_alpha
    assert (strength*cost<cutoff) == (model.target<=expected_alpha)
    chosen = model.selected(word)
    independent = independent_subset(layout.graph,chosen)
    assert len(independent) == expected_alpha and not layout.graph.subgraph(independent).number_of_edges()
    assert cost==model.price(chosen)
    item_cost, item_word = layout.native.complete(model.section(independent))
    assert item_cost == cost
    cover_tests, weighted_tests = all_local_completions(model)
    colors = nx.coloring.greedy_color(layout.graph,strategy='largest_first')
    count_colors = 1+max(colors.values())
    patterns = [{v for v,c in colors.items() if mask>>c & 1} for mask in range(1 << count_colors)]
    counts = []
    batch = []
    def literal(pair):
        price,named = pair
        assert all(named[v]==z for v,z in layout.pins.items()) and respects(named,model.observations)
        assert price == original_cost(layout.native,named) == model.price(model.selected(named))
        batch.append((price,named))
        if len(batch)==2:
            pp,_,rows,actual = checked_repeated_words(layout.native,layout.ref.pinned,strength,[w for _,w in batch])
            assert pp==pivots and tuple(p*strength for p,_ in batch) == actual
            counts.append(2*rows)
            batch.clear()
    for pair in (*prev,(cost,word),(item_cost,item_word)):
        literal(pair)
    for selected in patterns:
        p,w = layout.native.complete(model.section(selected))
        assert model.selected(w)==selected
        literal((p,w))
    assert not batch
    print("layout/old seed/target/base/aligned/rank, ordinary width, incumbent, optimum/cutoff; "
          "local and registered branch cases; full original clause evaluations",
          layout.native.decorated,seed,model.target,model.base,len(model.aligned),solver.rank,width,
          [strength*p for p,_ in prev],strength*cost,cutoff,cover_tests,weighted_tests,sum(counts),flush=True)
    return sum(counts)


def controls(decorated,old,alpha,seed):
    graph,_ = triangle_rich_cubic(old)
    source = independent_set_print(graph,decorated,repeats=1,seed=seed+decorated).native.printed
    layout = MeasuredCoverLanes(source,compact_prefix=False)
    assert nx.is_isomorphic(graph,layout.graph)
    free_words = []
    for special_false in (False,True):
        x = layout.fixed
        for v,end in layout.mixed.items():
            for site,sign in end:
                x |= (sign ^ int(special_false and (site,sign)==layout.special[v])) << site
        raw,word = layout.native.complete(x)
        assert raw == original_cost(layout.native,word) == 0
        assert all(word[v] == z for v,z in layout.pins.items())
        free_words.append(word)
    _,_,rows,scores = checked_repeated_words(layout.native,layout.ref.pinned,2*len(graph)+31,free_words)
    assert scores == (0,0)
    # The same raw clauses and same 29N observed names admit both a feasible YES and a feasible NO.
    outputs = [UnaryPlanarSelection(layout,k) for k in (alpha,alpha+1)]
    assert [[names for names,_ in x.observations] for x in outputs][0] == [names for names,_ in outputs[1].observations]
    assert outputs[0].observations!=outputs[1].observations
    return 2*rows+sum(compare(x,source,alpha,seed) for x in outputs)


def growing():
    for old in (nx.complete_graph(4),nx.circular_ladder_graph(6),nx.dodecahedral_graph(),joined_diamonds(8)):
        graph,_ = triangle_rich_cubic(old)
        n = len(graph)
        order = list(reversed(sorted(graph)))
        mask_edges = five_calibration_edges(graph)
        assert nx.is_planar(graph) and len(mask_edges)==5
        strength = 2*n+31
        threshold = Fraction(45*(7*strength+6)*n,32*strength)
        obtained = set()
        for k in range(n+1):
            thick,h,base = unary_threshold(graph,order,k)
            assert 0<=h<=4 and base == 7*n + graph.number_of_edges()+20+2*len(thick)+graph.subgraph(thick).number_of_edges()+h
            assert base-k<threshold<=base-k+1
            obtained.add(h)
        assert obtained <= set(range(5)) and len(obtained)>=2
        print("whole received cubic threshold arithmetic; old/free/thresholds/overlap prices",len(old),n,n+1,sorted(obtained),flush=True)


def non_ring_reception():
    old = nx.circular_ladder_graph(6)
    graph,_ = triangle_rich_cubic(old)
    printed = independent_set_print(graph,False,repeats=1,seed=10781).native.printed
    model = UnaryPlanarSelection.received(printed,5*old.number_of_edges()+6)
    layout = model.layout
    assert len(layout.graph)==228 and nx.is_isomorphic(layout.ref.old,old)
    try:
        diamond_order(layout.graph)
    except ValueError:
        pass
    else:
        raise AssertionError("the six-prism was accepted as a ring of old diamonds")
    # A nonoptimal full word checks the uncompressed original numbering on the larger host.
    named_cost,word = layout.native.complete(model.section(set()))
    assert named_cost==model.base==original_cost(layout.native,word) and respects(word,model.observations)
    print("non-ring received free sites, unary names, short native rows and literal cost",
          len(layout.graph),len(model.observations),len(printed),named_cost,flush=True)


def all_alignment_counts():
    graph,_ = triangle_rich_cubic(nx.MultiGraph([(0,1)]*3))
    supplied = independent_set_print(graph,False,repeats=1,seed=17811).native.printed
    layout = MeasuredCoverLanes(supplied)
    choices = {}
    for k in range(len(graph)+1):
        _,h,_ = unary_threshold(layout.graph,layout.order,k)
        choices.setdefault(h,k)
    assert set(choices)==set(range(5))
    for h,k in choices.items():
        model = UnaryPlanarSelection(layout,k)
        assert len(model.aligned)==h and all_local_completions(model)==(494,40774)
        price,word = layout.native.complete(model.section(set()))
        assert price==model.base==original_cost(layout.native,word) and respects(word,model.observations)
    print("all one-unit alignments on the same received graph, alignment and target",sorted(choices.items()),flush=True)


if __name__ == "__main__":
    growing()
    non_ring_reception()
    all_alignment_counts()
    print("complete original word–clause evaluations",
          sum(controls(d,g,a,seed) for d in (False,True) for g,a,seed in
              ((nx.MultiGraph([(0,1)]*3),16,17811),(nx.complete_graph(4),31,17811))),flush=True)
