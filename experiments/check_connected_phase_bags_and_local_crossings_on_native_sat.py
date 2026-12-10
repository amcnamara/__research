"""Exhaust the received K3,3 relay phases and verify complete native returns before/after price cuts."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product

import networkx as nx

from binary_path_measurements_at_the_original_sat_cutoff import optimize_received_width
from check_direction_basis_choices_on_original_planar_sat_words import original_cost, respects
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from connected_measured_phases_on_native_planar_sat_bundles import (
    ConnectedMeasuredPhases, balanced_host_bags, checked_bags, host_decomposition,
)
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut, received_measured_word
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes
from exchanging_equally_measured_sites_on_a_planar_sat_word import exchanged_exterior
from local_binary_relays_in_numbered_planar_sat_bundles import LocalBinaryCut
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic


def check_acquired_bags():
    cases = 0
    for graph in nx.graph_atlas_g():
        if not 1<=len(graph)<=6 or not nx.is_connected(graph):
            continue
        width,_ = nx.approximation.treewidth_min_fill_in(graph)
        found = balanced_host_bags(graph,width+1)
        bags = checked_bags(graph,found)
        assert max(map(len,bags)) <= (width+1)*len(graph).bit_length()
        also = checked_bags(graph,host_decomposition(graph))
        assert max(map(len,also)) <= (width+1)*len(graph).bit_length()
        cases += 1
    clique = nx.complete_graph(7)
    assert balanced_host_bags(clique,3) is None
    assert checked_bags(clique,balanced_host_bags(clique,4))
    print("acquired host bag comparisons and failed separator budget",cases,flush=True)


def compare(printed,layout,opposite,full):
    edges = [(i,j,int((i,j) not in opposite)) for i in range(3) for j in range(3,6)]
    case = LocalBinaryCut(layout,edges,1)
    reader = ConnectedMeasuredPhases(printed,layout.pins,case.observations,max_arity=8)
    n = len(layout.graph)
    strength = 2*n+31
    pivots = (7*strength+6)*n//2
    cutoff = Fraction(45*pivots,16)
    assert len(reader.moves)==6 and max(map(len,reader.phases_at.values()))<=6
    assert all(nx.is_connected(layout.graph.subgraph(t)) for t in reader.footprints)
    physical_site = {abs(layout.native.mapping[v]):i for i,v in enumerate(layout.native.sites)}
    pair_count = 0
    for sites, _ in case.observations:
        if len(sites) == 2:
            u,v = (layout.prices.site_group[physical_site[t]] for t in sites)
            assert layout.graph.has_edge(u,v)
            pair_count += 1
    assert sum(mask.bit_count()-1 for mask in reader.moves)==pair_count
    cut = MeasuredBankCut(reader.repair)
    logical = nx.Graph(list(cut.interactions))
    assert cut.full and nx.is_isomorphic(logical,nx.complete_bipartite_graph(3,3))
    try:
        received_measured_word(printed,layout.pins,case.observations)
    except ValueError as err:
        assert 'cannot all be made submodular' in str(err)
    else:
        raise AssertionError("the frustrated phase graph passed a switchability test")
    # With the very same predicate positions, erase the relays and observe the prior distant paths.
    try:
        ConnectedMeasuredPhases(printed,layout.pins,case.image.observations)
    except ValueError as err:
        assert 'disconnected free-bundle footprint' in str(err)
    else:
        raise AssertionError("a disconnected phase footprint entered the host proof")
    batch = []
    native_rows = 0
    def complete(price,named,record):
        nonlocal native_rows
        assert respects(named,case.observations) and all(named[v]==z for v,z in layout.pins.items())
        assert price==original_cost(layout.native,named)
        if record:
            batch.append((price,named))
            if len(batch)==2:
                pp,_,rows,scores = checked_repeated_words(layout.native,layout.ref.pinned,strength,[w for _,w in batch])
                assert pp==pivots and tuple(s*strength for s,_ in batch)==scores
                native_rows+=2*rows
                batch.clear()
    tables = [(groups,ends,weight) for _,groups,ends,weight in layout.prices.tables]
    mask_words = {cut.exterior(s):s for s in range(64)}
    hist = defaultdict(int)
    table_cases = 0
    for bits in product((0,1),repeat=6):
        x, original = case.section(bits),case.image.section(bits)
        mask = mask_words.pop(x)
        for groups,ends,weight in tables:
            def literal_price(y):
                counts = [0,0]
                for slot,pair in enumerate(zip(*ends,strict=True)):
                    counts[slot//15] += all(((y>>site)&1)!=sign for site,sign in pair)
                return min(counts)
            assert literal_price(x)==literal_price(original)
            table_cases += weight
        actual = case.image.base+2*case.image.errors(bits)
        assert cut.cost(mask)==actual
        short,named = layout.native.complete(x)
        assert short==actual and case.image.read(named)==bits
        complete(short,named,full)
        hist[short]+=1
    assert not mask_words
    exact_word,exact = reader.exact(bag_budget=6)
    tree = host_decomposition(reader.host)
    assert reader.exact(tree)[1] == exact
    incomplete = nx.Graph()
    incomplete.add_node(frozenset(reader.host)-{min(reader.host)})
    try:
        reader.exact(incomplete)
    except ValueError as err:
        assert 'covering' in str(err)
    else:
        raise AssertionError("an incomplete host decomposition was accepted")
    try:
        reader.exact(tree,bag_budget=exact['lifted_bag']-1)
    except ValueError:
        pass
    else:
        raise AssertionError("an insufficient exact bag budget was accepted")
    assert exact['cost']==min(hist) and exact['host_width']==3
    width_cost,width_word,width = optimize_received_width(printed,layout.pins,case.observations,3)
    assert width==3 and width_cost==exact['cost']
    complete(width_cost,width_word,True)
    complete(exact['cost'],exact_word,True)
    before = reader.repair.repair()
    after,_ = exchanged_exterior(reader.repair,before)
    earlier = []
    for x in (before.word,after):
        p,w=layout.native.complete(x)
        earlier.append(strength*p)
        complete(p,w,True)
    reports = []
    for period in (1,2,4,6,10,20):
        w,report = reader.bands(period)
        assert report['lower']<=min(hist)<=report['cost'] and report['cost']-min(hist)<=report['omitted']
        assert report['total_range']==36
        complete(report['cost'],w,True)
        reports.append((period,report['omitted'],strength*report['cost']))
    assert reports[-1][1]==0 and reports[-1][2]==strength*width_cost
    assert not batch and (strength*width_cost<cutoff)==(len(opposite)==1)
    print("layout, exceptional signs, local links, footprint sizes, host/phase/lifted width; "
          "initial, exact, cutoff; omitted band prices and actual losses; local star checks and literal evaluations",
          layout.native.decorated,len(opposite),pair_count,sorted(map(len,reader.footprints)),
          (exact['host_width'],width,exact['lifted_bag']),earlier,width_cost*strength,cutoff,
          reports,table_cases,native_rows,flush=True)
    return native_rows


def run(decorated,full):
    graph,_ = triangle_rich_cubic(nx.complete_graph(4))
    printed = independent_set_print(graph,decorated,repeats=1,seed=740715+decorated).native.printed
    layout = MeasuredCoverLanes(printed)
    subtotal = sum(compare(printed,layout,s,full) for s in ({(0,3)},{(0,3),(1,4)}))
    return subtotal + passing_with_a_price_cut(printed,layout) + five_phase_comparison(printed,layout)


def passing_with_a_price_cut(printed,layout):
    edges = [(i,j,int((i,j)!=(0,3))) for i in range(3) for j in range(3,6)]
    case = LocalBinaryCut(layout,edges,7)
    reader = ConnectedMeasuredPhases(printed,layout.pins,case.observations,max_arity=8)
    period = 7
    candidates = []
    for root in reader.host:
        depth = nx.single_source_shortest_path_length(reader.host,root)
        intervals = []
        for f in reader.factors:
            depths = [depth[v] for i in f.sites for v in reader.footprints[i]]
            intervals.append((min(depths),max(depths),f.oscillation()))
        charge = min(sum(w for a,b,w in intervals if a+(h-a)%period<=b) for h in range(period))
        if charge:
            candidates.append((charge,root))
    charge,root = min(candidates)
    named,report = reader.bands(period,root=root)
    assert charge==report['omitted']>0
    worst = max(product((0,1),repeat=6),key=case.image.errors)
    wrong,opposite = layout.native.complete(case.section(worst))
    assert case.image.errors(worst)==8 and respects(opposite,case.observations)
    n = len(layout.graph)
    strength = 2*n+31
    pivots,_,rows,scores = checked_repeated_words(layout.native,layout.ref.pinned,strength,[named,opposite])
    assert scores==(strength*report['cost'],strength*wrong)
    limit = Fraction(45*pivots,16)
    assert scores[0]<=strength*(report['lower']+charge)<limit<=scores[1]
    print("period-seven genuine omitted price, certified upper, passing and failing measured losses",
          layout.native.decorated,strength*charge,strength*(report['lower']+charge),scores,
          "literal evaluations",2*rows,flush=True)
    return 2*rows


def five_phase_comparison(printed,layout):
    edges = [(i,j,int((i,j)==(0,1))) for i,j in combinations(range(5),2)]
    case = LocalBinaryCut(layout,edges,1)
    reader = ConnectedMeasuredPhases(printed,layout.pins,case.observations,max_arity=8)
    try:
        optimize_received_width(printed,layout.pins,case.observations,3)
    except ValueError as err:
        assert 'exceeds' in str(err)
    else:
        raise AssertionError("the width-three reader accepted the complete five-phase graph")
    old_cost,old_word,width = optimize_received_width(printed,layout.pins,case.observations,4)
    exact,report = reader.exact(bag_budget=5)
    assert width==4 and report['cost']==old_cost
    canonical = reader.repair.repair()
    improved,_ = exchanged_exterior(reader.repair,canonical)
    prior = [layout.native.complete(x) for x in (canonical.word,improved)]
    n = len(layout.graph)
    strength = 2*n+31
    pivots,_,rows,now = checked_repeated_words(layout.native,layout.ref.pinned,strength,[exact,old_word])
    _,_,before_rows,old = checked_repeated_words(layout.native,layout.ref.pinned,strength,[w for _,w in prior])
    limit = Fraction(45*pivots,16)
    assert rows==before_rows and now==(strength*old_cost,)*2
    assert now[0]<limit<=min(old)
    for word in (exact,old_word,prior[0][1],prior[1][1]):
        assert respects(word,case.observations) and all(word[v]==b for v,b in layout.pins.items())
    print("five measured phases, prior width 3 declines, width 4 and host optima, canonical and exchange",
          layout.native.decorated,now,old,"literal evaluations",4*rows,flush=True)
    return 4*rows


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument('--screen',action='store_true',help="still check every local word and score all returned registered assignments")
    args=parser.parse_args()
    check_acquired_bags()
    print("total registered original word–clause evaluations",sum(run(d,not args.screen) for d in (False,True)))
