"""Verify both signs of two frustrated path programs against all their complete native words."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

import networkx as nx

from check_arbitrary_words_on_three_neighbor_sat_eliminations import old_optimum, signed_source
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds
from binary_path_measurements_at_the_original_sat_cutoff import (
    BinaryPathClauses, BinaryPathCut, optimize_received_width, ternary_clause_program,
)
from check_direction_basis_choices_on_original_planar_sat_words import measurement, original_cost, respects
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_six_measured_planar_sat_names_against_all_completions import pivot_minimum
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut, received_measured_word
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes, diamond_order, tune_additive_cutoff
from exchanging_equally_measured_sites_on_a_planar_sat_word import exchanged_exterior
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def local_controls():
    checks = 0
    for signs in product((1,-1), repeat=3):
        row = tuple(sign*v for sign,v in zip(signs,(1,2,3)))
        predicates = ternary_clause_program([row])
        for bits in product((0,1), repeat=3):
            old = all(bits[abs(v)-1] == int(v < 0) for v in row)
            prices = []
            for y in (0,1):
                choices = (*bits,y)
                prices.append(sum(choices[u-1] == a and choices[v-1] == b for u,a,v,b in predicates))
                checks += 1
            assert min(prices)==3+old
    for p,q,x,y,z,t in product((2,3),(2,3),*(4 * [(0,1)])):
        # Lane 8 or 9 in the opposite bank and lane 10 in the same bank.
        def bank(level, a, b, color):
            plain = set(range(level))
            return plain | ({color} if a else set()), plain | {14} | ({10} if b else set())
        first, second = bank(p,x,y,8), bank(q,z,t,9)
        assert min(len(a&b) for a,b in zip(first,second)) == min(p,q)
        assert min(p+x,p+y) == p+x*y
        checks += 1
    print("signed ternary truth cases and complete colored binary bank tables",checks,flush=True)


def path_inventory(measurements, image):
    paths = nx.Graph()
    units = set()
    for names, _ in measurements:
        if len(names)==2:
            paths.add_edge(*names)
        else:
            assert len(names)==1 and names[0] not in units
            units.add(names[0])
    assert not units & set(paths) and nx.is_forest(paths)
    assert max(dict(paths.degree()).values()) == 2
    sizes = tuple(sorted(map(len, nx.connected_components(paths))))
    assert sizes == tuple(sorted(map(len, image.paths.values())))
    assert len(measurements)==30*len(image.layout.graph)-len(image.variables)
    return sizes


def amplified_old_gap():
    sources = [signed_source(flag) for flag in (False,True)]
    assert tuple(map(old_optimum,sources)) == (0,2)
    for rows in sources:
        phases = Counter(v for u,_,w,_ in ternary_clause_program(rows) for v in (u,w))
        assert len(rows)==36 and max(phases.values())==25
    for copies in (2,5,12):
        s = 36*copies
        target = 3*s+copies
        cells = (10*s+3+75)//76
        graph, _ = triangle_rich_cubic(joined_diamonds(cells))
        order = diamond_order(graph)
        thick, zeros, base = tune_additive_cutoff(graph,order,10*s,0,target)
        n = len(graph)
        strength = 2*n+31
        pivots = (7*strength+6)*n//2
        limit = Fraction(45*pivots,16)
        good, bad = (strength*(base+2*(3*s+per_copy*copies)) for per_copy in (0,2))
        assert 1<=zeros<=3 and len(thick)<n and n<=11*s
        assert min(limit-good,bad-limit)>=Fraction(pivots,18*88)
        print("amplified 1/18 old gap, copies/bundles/pivots/YES/threshold/NO",
              copies,n,pivots,good,limit,bad,flush=True)


def erase_lane_colors(image, exterior):
    """Transport the same affine choices to one uncolored lane at every vertex, including true sign offsets."""
    new = exterior
    permutation = {}
    native = image.layout.native
    for a, b in image.rotations.values():
        if a == b:
            continue
        sa, oa = measurement(native, (a,), 0)
        sb, ob = measurement(native, (b,), 0)
        permutation[sa[0]] = (sb[0], oa^ob)
        permutation[sb[0]] = (sa[0], oa^ob)
        if (((exterior>>a[0])&1)^a[1]) != (((exterior>>b[0])&1)^b[1]):
            new ^= (1<<a[0]) | (1<<b[0])
    rows = []
    for sites, bit in image.observations:
        mapped = []
        for s in sites:
            name, offset = permutation.get(s, (s,0))
            mapped.append(name)
            bit ^= offset
        rows.append((tuple(mapped),bit))
    return new, rows


def all_received_words(image, layout, target, original, *, full):
    n = len(layout.order)
    strength = 2*n+31
    pivots = (7*strength+6)*n//2
    obs = image.observations
    sizes = path_inventory(obs,image)
    repair = MeasuredNativeRepair(layout.reader, layout.pins, obs)
    cut = MeasuredBankCut(repair)
    assert cut.full and len(cut.moves)==len(image.variables)
    assert len(cut.interactions)==len(image.edges)
    assert not nx.check_planarity(nx.Graph(list(cut.interactions)))[0]
    masks = {cut.exterior(i):cut.cost(i) for i in range(1<<len(cut.moves))}
    native = layout.native
    before = repair.repair()
    after, _ = exchanged_exterior(repair, before)
    earlier = []
    for x in (before.word,after):
        price, named = native.complete(x)
        assert price == original_cost(native,named) and respects(named,obs)
        earlier.append(strength*price)
    try:
        received_measured_word(original, layout.pins, obs)
    except ValueError as error:
        assert "cannot all be made submodular" in str(error), str(error)
    else:
        raise AssertionError("the frustrated pair price was treated as switchable")
    dp_cost, dp_word, width = optimize_received_width(original,layout.pins,obs,4)
    assert respects(dp_word,obs) and all(dp_word[v]==z for v,z in layout.pins.items())
    assert dp_cost == original_cost(native,dp_word)
    numerical = Counter()
    exact, count, native_count = None, 0, 0
    worst_extra = -1
    batch = []
    def registered(x, named):
        nonlocal native_count
        batch.append((x,named))
        if len(batch)==2:
            pp,_,rows,prices = checked_repeated_words(native,layout.ref.pinned,strength,[w for _,w in batch])
            assert pp==pivots and tuple(c*strength for c,_ in batch) == prices
            native_count += 2*rows
            batch.clear()
    for bits in product((0,1), repeat=len(image.variables)):
        failed = sum((bits[image.index[u]]^bits[image.index[v]]) != z for u,v,z in image.edges)
        assert failed == image.errors(bits)
        exterior = image.section(bits)
        price = image.base+2*failed
        assert masks.pop(exterior) == price
        ordinary,mixed,constant = layout.prices.prices(exterior).actual
        expected_ordinary = 3*n + layout.graph.subgraph(image.thick).number_of_edges()
        assert ordinary==expected_ordinary and not constant and ordinary+mixed==price
        assert pivot_minimum(native,exterior)==price
        nr, named = native.complete(exterior)
        assert respects(named,obs) and all(named[v]==z for v,z in layout.pins.items())
        assert image.read(named)==bits and nr==price==original_cost(native,named)
        if full:
            registered(price,named)
        numerical[failed] += 1
        count += 1
        if exact is None or price < exact[0]:
            exact = (price,named)
        uncolored, wrong_rows = erase_lane_colors(image,exterior)
        raw_ordinary,raw_mixed,raw_pin = layout.prices.prices(uncolored).actual
        assert raw_mixed==mixed and raw_pin==0
        if raw_ordinary-ordinary > worst_extra:
            worst_extra = raw_ordinary-ordinary
            wrong = (uncolored,wrong_rows,price)
    assert not masks and worst_extra>0
    assert dp_cost==exact[0] and (16*strength*dp_cost<45*pivots)==(min(numerical)<=target)
    wrong_cost, wrong_named = native.complete(wrong[0])
    assert wrong_cost==original_cost(native,wrong_named)==wrong[2]+worst_extra
    assert respects(wrong_named,wrong[1]) and all(wrong_named[v]==b for v,b in layout.pins.items())
    registered(dp_cost,dp_word)
    registered(wrong_cost,wrong_named)
    for price,x in zip(earlier,(before.word,after)):
        _, named = native.complete(x)
        registered(price//strength,named)
    assert not batch
    print("layout, vertices/edges, path sizes, targets, minimum histogram, base, canonical/exchange, "
          "width/optimal loss, uncolored excess, strict budget, all short words, full clause evaluations",
          native.decorated,(len(image.variables),len(image.edges)),sizes,sum(z for _,_,z in image.edges),
          sorted(numerical.items()),image.base,tuple(earlier),(width,dp_cost*strength),worst_extra*strength,
          Fraction(45*pivots,16),count,native_count,flush=True)
    return native_count


def physical(decorated, full):
    rich,_ = triangle_rich_cubic(nx.MultiGraph([(0,1)]*3))
    original = independent_set_print(rich,decorated,repeats=1,seed=92113+decorated).native.printed
    layout = MeasuredCoverLanes(original)
    total = 0
    for edges, masks, target in (
        (list(combinations(range(5),2)), ({(0,1)},set()), 3),
        ([(i,j) for i in range(3) for j in range(3,6)], ({(0,3)}, {(0,3),(1,4)}), 1),
    ):
        records = []
        for flip in masks:
            image = BinaryPathCut(layout,[(i,j,int((i,j) not in flip)) for i,j in edges],target)
            records.append(image.observations)
            total += all_received_words(image,layout,target,original,full=full)
        assert [s for s,_ in records[0]] == [s for s,_ in records[1]]
        assert records[0] != records[1]
    # Every old ternary word and both independent auxiliary bits pass through the literal price.
    row_pairs = [(1,-2,3), (-1,2,3)]
    predicates = ternary_clause_program(row_pairs)
    image = BinaryPathClauses(layout,predicates,6)
    optimum = {}
    for bits in product((0,1), repeat=len(image.variables)):
        x = image.section(bits)
        price,named = layout.native.complete(x)
        assert image.read(named)==bits and respects(named,image.observations)
        assert price == original_cost(layout.native,named) == image.base+2*image.errors(bits)
        key = bits[:3]
        optimum[key] = min(optimum.get(key,price),price)
    for key, price in optimum.items():
        errors = sum(all(key[abs(lit)-1]==int(lit<0) for lit in row) for row in row_pairs)
        assert price==image.base+2*(6+errors)
    print("signed two-clause program on actual input, enumerated full short words",decorated,32,flush=True)
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--screen",action="store_true",help="check all short words and the registered extrema")
    args = parser.parse_args()
    local_controls()
    amplified_old_gap()
    print("original repeated clause evaluations",sum(physical(d,not args.screen) for d in (False,True)))
