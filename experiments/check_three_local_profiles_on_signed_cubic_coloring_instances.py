"""Direct gadget enumeration, anonymous cubic graph recovery and complete signed prices."""

from collections import Counter
from itertools import combinations, product
from random import Random
import gc
import sys

import networkx as nx

from affine_component_profiles_for_three_shore_sat_matchings import component_edges, component_matching
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
from check_unconditioned_three_occurrence_native_sources import transformed
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import matching_image, regular_word
from inverting_the_fifteen_copy_fixed_phase_matching_print import low_loss_word
from rainbow_matchings_in_the_compact_sat_source import buckets, projection, rainbow_word
from reading_mixed_matching_sat_by_the_total_shore_size import counted_selection
from recovering_three_colored_cubic_graphs_from_sat_matching_profiles import (
    edge_coloring_matching, graph_copies, layer_matching_candidate, round_private_choices,
)
from selecting_nonseparating_matchings import matchings, neighbors
from three_shore_sat_matching_by_independent_color_parities import parity_basis, ranked_matching, select_on_chart


def from_layers(layers):
    """The constructors receive only the resulting triples, or the switched SAT print."""
    m = len(layers[0])
    n = 2*m//3
    if len(layers) != 3 or any(len(g) != m or
            Counter(v for pair in g for v in pair) != Counter({v:3 for v in range(n)}) or
            any(u == v for u,v in g) for g in layers):
        raise ValueError("expected three labelled cubic layers")
    rows = []
    for e in range(m):
        a, d = 5*e, 3*n+3*e
        for c in range(3):
            u, v = layers[c][e]
            rows.extend(((a,a+1+c,3*u+c),(a+1+c,a+1+c,d+c),(a+1+c,a,3*v+c)))
        rows.extend((a+4,a+4,d+c) for c in range(3))
    return 5*m, tuple(rows)


def encoded_graph(graph):
    nodes = {v:i for i,v in enumerate(sorted(graph))}
    pairs = [(nodes[u],nodes[v]) for u,v in graph.edges()]
    return from_layers([pairs]*3)


def local_and_alignment():
    rows = [(0,c+1,c) if p == 0 else (c+1,c+1,6+c) if p == 1 else (c+1,0,3+c)
            for c in range(3) for p in range(3)]
    rows += [(4,4,6+c) for c in range(3)]
    witnesses = []
    projected = 0
    for mask in range(1 << 12):
        picked = [t for i,t in enumerate(rows) if mask >> i & 1]
        if any(Counter(t[s] for t in picked) != Counter(range(5)) for s in (0,1)):
            continue
        projected += 1
        if all(sum(t[2] == 6+c for t in picked) == 1 for c in range(3)):
            witnesses.append((mask, tuple(t[2] for t in picked if t[2]<6)))
    assert projected == 9 and witnesses == [(661,(0,3)),(1194,(1,4)),(2386,(2,5))]
    print("4,096 local subset masks, 9 two-shore and 3 complete choices", witnesses)
    pairs = list(nx.complete_bipartite_graph(3,3).edges())
    def perfect_labels(edges):
        return {frozenset(ids) for ids in combinations(range(9),3)
                if len({v for i in ids for v in edges[i]}) == 6}
    rng = Random(5793)
    third = list(pairs)
    while perfect_labels(pairs) & perfect_labels(third):
        rng.shuffle(third)
    q, ts = from_layers([pairs, pairs, third])
    assert graph_copies(ts,0,1) is None and edge_coloring_matching(q,ts).selection is None
    # Every candidate leaves one common matching for the first and last layer.
    assert not any(len(a | b | c) == 9 for a,b,c in
                   product(perfect_labels(pairs),perfect_labels(pairs),perfect_labels(third)))
    private_bad = list(encoded_graph(nx.complete_bipartite_graph(3,3))[1])
    # Cross two satellite colors while retaining every third-shore degree.
    u, v = 9, 21
    a, b = private_bad[u], private_bad[v]
    private_bad[u], private_bad[v] = (*a[:2], b[2]), (*b[:2], a[2])
    assert graph_copies(private_bad,0,1) is None
    print("216 independent layer-matching combinations and crossed private banks rejected")


def color_count(graph):
    """Enumerate the first color, then independently alternate each even residual cycle."""
    vertices, edges = set(graph), {tuple(sorted(e)) for e in graph.edges()}
    count, complements = 0, Counter()
    for first in matchings(neighbors(edges,vertices),vertices):
        residual = nx.Graph()
        residual.add_nodes_from(vertices)
        residual.add_edges_from(edges-first)
        lengths = tuple(sorted(map(len,nx.connected_components(residual))))
        complements[lengths] += 1
        if all(length % 2 == 0 for length in lengths):
            count += 1 << len(lengths)
    return count, complements


def received_cases():
    rng = Random(98764)
    for graph in (nx.complete_bipartite_graph(3,3), nx.petersen_graph(),
                  nx.circular_ladder_graph(8), nx.circular_ladder_graph(24)):
        n, m = len(graph), graph.number_of_edges()
        q, ts = encoded_graph(graph)
        for a,b in combinations(range(3),2):
            _, allow = projection(ts,range(len(ts)),a,b)
            assert len(allow) == len(ts)
            basis, consistent = parity_basis(ts,allow,a,b)
            assert consistent and len(basis) == (2*m+2*n-2 if (a,b)==(0,1) else 3*n-2)
            local = component_edges(ts,allow,a,b)
            assert all(len(parity_basis(ts,p,a,b)[0]) == (2 if (a,b)==(0,1) else 4) for p in local)
        perms = [rng.sample(range(q),q) for _ in range(3)]
        order = rng.sample(range(3),3)
        received = [tuple(perms[s][t[s]] for s in order) for t in ts]
        rng.shuffle(received)
        scopes = {s*q+v: set() for s in range(3) for v in range(q)}
        for e,t in enumerate(received):
            for s,v in enumerate(t):
                scopes[s*q+v].add(e)
        record = {}
        assert counted_selection(scopes,{e:e//q for e in scopes},record=record) is None
        assert record["slack"] == 2*m
        assert rainbow_word(received,q) is None and ranked_matching(q,received).status == "rank cap"
        assert component_matching(q,received).status == "nonaffine"
        new = edge_coloring_matching(q,received)
        if nx.is_bipartite(graph):
            assert new.status == "perfect" and len(new.selection) == q
        else:
            assert new.status == "nonbipartite" and new.selection is None
        print("graph vertices, triples, status and old minimum global rank", n,len(ts),new.status,3*n-2)
    petersen = color_count(nx.petersen_graph())
    assert petersen == (0,Counter({(5,5):6}))
    assert color_count(nx.complete_bipartite_graph(3,3)) == (12,Counter({(6,):6}))
    small = nx.MultiGraph([(0,1)]*3)
    q, ts = encoded_graph(small)
    assert edge_coloring_matching(q,ts).status == ranked_matching(q,ts).status == "perfect"
    # Layer vertex names and the orientations of the edges can change independently.
    pairs = list(nx.complete_bipartite_graph(3,3).edges())
    layers = []
    for c in range(3):
        names = rng.sample(range(6),6)
        layers.append([tuple(names[v] for v in (e if rng.getrandbits(1) else e[::-1])) for e in pairs])
    q, ts = from_layers(layers)
    assert edge_coloring_matching(q,ts).status == "perfect"
    print("12 labelled K3,3 colorings, 6 Petersen odd complements, supplied-frame-free positive")


def compare_layers():
    pairs = list(nx.complete_bipartite_graph(3,3).edges())
    cases = (([8,4,7,2,5,6,3,1,0],0,2), ([6,3,2,4,8,1,0,5,7],1,4),
             ([5,6,1,4,7,2,3,8,0],1,0))
    for perm, number, distance in cases:
        third = [pairs[i] for i in perm]
        q, ts = from_layers([pairs,pairs,third])
        common = [comb for comb in combinations(range(9),3)
                  if all(len({v for i in comb for v in g[i]}) == 6 for g in (pairs,third))]
        assert len(common) == number
        decision = layer_matching_candidate(q,ts)
        counts = [Counter(ts[e][s] for e in decision.selection) for s in range(3)]
        measured = sum(abs(shore[v]-1) for shore in counts for v in range(q))
        assert measured == distance and decision.trials == 18
        assert edge_coloring_matching(q,ts).selection is None
        assert rainbow_word(ts,q) is None and ranked_matching(q,ts).status == "rank cap"
        # Directly enumerate each complete component table in the other two projections.
        for a,b in ((0,2),(1,2)):
            sizes = []
            for part in component_edges(ts, range(len(ts)), a,b):
                groups = list(buckets(ts,part,a).values())
                profiles = set()
                def walk(i, covered, mask):
                    if i == len(groups):
                        profiles.add(mask)
                        return
                    for e in groups[i]:
                        name = 1 << ts[e][b]
                        if not covered & name:
                            walk(i+1,covered | name,mask ^ (1 << ts[e][3-a-b]))
                walk(0,0,0)
                sizes.append(len(profiles))
            assert any(n & (n-1) for n in sizes)
        print("misaligned labelled graphs, true common matchings and best of 18 deviations",
              perm,number,measured)


def petersen_defect():
    from z3 import Bool, Not, PbEq, PbLe, Solver, sat, unsat

    q, ts = encoded_graph(nx.petersen_graph())
    xs = [Bool("used_%d" % e) for e in range(len(ts))]
    groups = [g for s in range(3) for g in buckets(ts,range(len(ts)),s).values()]
    wrong = [Not(PbEq([(xs[e],1) for e in row],1)) for row in groups]
    for cap, expected in ((3,unsat),(4,sat)):
        solver = Solver()
        solver.add(PbLe([(f,1) for f in wrong],cap))
        assert solver.check() == expected
        if expected == sat:
            model = solver.model()
            selected = {e for e,x in enumerate(xs) if bool(model.eval(x,model_completion=True))}
            assert sum(len(selected.intersection(row)) != 1 for row in groups) == 4
    decision = layer_matching_candidate(q,ts)
    counts = [Counter(ts[e][s] for e in decision.selection) for s in range(3)]
    assert sum(abs(shore[v]-1) for shore in counts for v in range(q)) == 4
    print("Petersen source has exact unrestricted defect four; a received graph gives deviation four")


def arbitrary_private_rounding():
    tight = Counter()
    prices = {}
    for mask in range(1 << 12):
        first, middle, last = ([mask >> (3*j+h) & 1 for j in range(3)] for h in range(3))
        satellite = [mask >> (9+j) & 1 for j in range(3)]
        counts = [sum(first),sum(last),sum(satellite),sum(satellite)]
        counts.extend(middle[j]+values[j] for j in range(3) for values in (first,last,satellite))
        faults = sum(n != 1 for n in counts)
        absolute = sum(abs(n-1) for n in counts)
        edits = min(sum((first[j] != (j == c)) + (last[j] != (j == c)) for j in range(3))
                    for c in range(3))
        assert edits <= faults <= absolute
        key = tuple(first),tuple(last)
        best = prices.get(key,(len(counts)+1,3*len(counts)))
        prices[key] = min(faults,best[0]),min(absolute,best[1])
        if edits == faults:
            tight[edits] += 1
    assert tight == {0:3,2:12,4:4}
    for (first,last),price in prices.items():
        a, b = sum(first), sum(last)
        common = sum(x & y for x,y in zip(first,last,strict=True))
        term = a+b-2*common + max(0,common-1) + int(a+b==0)
        assert price == (int(a!=1)+int(b!=1)+term, abs(a-1)+abs(b-1)+term)
    rng = Random(54291)
    pairs = list(nx.complete_bipartite_graph(3,3).edges())
    for third in (pairs,[pairs[i] for i in [8,4,7,2,5,6,3,1,0]]):
        q, ts = from_layers([pairs,pairs,third])
        copies = graph_copies(ts,0,1,require_alignment=False)
        for _ in range(128):
            selected = {e for e in range(len(ts)) if rng.getrandbits(1)}
            rounded = round_private_choices(ts,copies,2,selected)
            costs = []
            for candidate in (selected,rounded):
                counts = [Counter(ts[e][s] for e in candidate) for s in range(3)]
                costs.append((sum(row[v] != 1 for v in range(q) for row in counts),
                              sum(abs(row[v]-1) for v in range(q) for row in counts)))
            assert all(b <= a for a,b in zip(*costs,strict=True))
    print("4,096 arbitrary private masks and 256 full rounded selections checked for both objectives")


def physical(unaligned=False):
    graph = nx.complete_bipartite_graph(3,3)
    if unaligned:
        pairs = list(graph.edges())
        third = [pairs[i] for i in [6,3,2,4,8,1,0,5,7]]
        q, ts = from_layers([pairs,pairs,third])
    else:
        q, ts = encoded_graph(graph)
    rows, copies = regularize_five(matching_image((tuple(range(q)),)*3,ts).rows())
    del copies
    assert len(rows) == 4604850
    rows, naming = transformed(rows,Random(965003 if unaligned else 36630+len(graph)))
    del naming
    chart, _, incumbent, cost = low_loss_word(rows)
    record = {}
    assert counted_selection(chart.scopes,chart.shores,record=record) is None and record["slack"] == 18
    old_global, _ = select_on_chart(chart)
    assert old_global.status == "rank cap"
    new, selected = select_on_chart(chart, solver=edge_coloring_matching)
    if unaligned:
        assert selected is None
        new, selected = select_on_chart(chart,solver=layer_matching_candidate,require_perfect=False)
    else:
        old_affine, _ = select_on_chart(chart, solver=component_matching)
        assert old_affine.status == "nonaffine" and new.status == "perfect"
    bits, price = chart.extend(selected)
    assert price == boolean_score(rows,bits) and cost == boolean_score(rows,incumbent)
    assert (cost, price) == ((990,120) if unaligned else (540,0))
    print("signed regular input, unaligned, previous and new",len(rows),unaligned,cost,price, flush=True)
    for d in (False,True):
        old, full = complete_native(rows,incumbent,d), complete_native(rows,bits,d)
        assert old[2] == cost and full[2] == price
        print("complete numbered words",d,old,full,flush=True)


def physical_petersen():
    q, ts = encoded_graph(nx.petersen_graph())
    candidate = layer_matching_candidate(q,ts)
    chosen = [int(i in candidate.selection) for i in range(len(ts))]
    image = matching_image((tuple(range(q)),)*3,ts)
    rows, copies = regularize_five(image.rows())
    word, price = regular_word(image,copies,chosen)
    del image, copies
    assert len(rows) == 7674750 and price == boolean_score(rows,word) == 120
    for d in (False,True):
        scored = complete_native(rows,word,d)
        assert scored[2] == 120
        print("Petersen forward native",d,scored,flush=True)


if __name__ == "__main__":
    chosen = set(sys.argv[1:] or ("finite","physical","misaligned","petersen"))
    if "finite" in chosen:
        local_and_alignment()
        received_cases()
        compare_layers()
        petersen_defect()
        arbitrary_private_rounding()
    # Millions of immutable printed triples stay live through the check. Repeated
    # cyclic-GC scans visit that whole array while small temporary tuples churn.
    for name, check in (("physical",physical),("misaligned",lambda: physical(True)),("petersen",physical_petersen)):
        if name in chosen:
            gc.collect()
            gc.disable()
            try:
                check()
            finally:
                gc.enable()
