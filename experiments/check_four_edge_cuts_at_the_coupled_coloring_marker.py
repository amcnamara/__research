"""Matched simple cubic inputs and an independent matching-based check of their ports."""

from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv

import networkx as nx

from four_edge_cuts_at_the_coupled_coloring_marker import caps, kernel_flow, short_parts, solve
from four_port_marker_after_petersen_recovery import FourPortMarker, recovered_coloring
from deciding_the_coupled_marker_on_recognized_cubic_reductions import Outside, decide
from four_terminals_for_pinned_plane_matchings import FourPole
from recovering_a_coupled_flow_through_petersen_six_terminals import hull, valid
from selecting_nonseparating_matchings import matchings, neighbors


def blocks():
    h = nx.Graph()
    for i in range(9):
        h.add_edges_from([(i, (i + 1) % 9), (9 + i, 9 + (i + 4) % 9), (i, 9 + i)])
    h.remove_edges_from([(9, 13), (1, 2)])
    equal = nx.petersen_graph()
    equal.remove_nodes_from([0, 1])
    different = nx.petersen_graph()
    different.remove_edges_from([(0, 1), (3, 8)])
    return [(h, (9, 13, 1, 2)), (equal, (4, 5, 2, 6)), (different, (0, 1, 3, 8))]


def trap_counts(h, ports):
    """A component with odd order and no free ends is a closed odd cycle."""
    adj = neighbors(h.edges, h.nodes)
    counts = {}
    for mask in range(16):
        if mask.bit_count() % 2:
            continue
        fixed = {v for j, v in enumerate(ports) if mask >> j & 1}
        ends = set(ports) - fixed
        c = Counter()
        for matching in matchings(adj, set(h) - fixed):
            rest = h.copy()
            rest.remove_edges_from(matching)
            c[any(len(s) % 2 and s.isdisjoint(ends)
                  for s in nx.connected_components(rest))] += 1
        counts[mask] = (c[True], sum(c.values()))
    return counts


def check_piece(h, p, expected):
    pole = FourPole(h, p)
    counts = pole.table(pole.selector([]))
    words = [(0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0)]
    assert tuple(counts.get(w, 0) for w in words) == expected
    outcomes = caps(h, p)
    for (mate, same), witness in outcomes.items():
        assert (witness is not None) == any((w[0] == w[mate]) == same for w in counts)
    assert nx.is_connected(h) and not list(nx.bridges(h)) and nx.girth(h) >= 5
    assert min(nx.shortest_path_length(h, u, v) for u, v in combinations(p, 2)) >= 2
    assert all(nx.shortest_path_length(h, p[i], p[i+1]) >= 3 for i in (0, 2))
    # Subset cuts give the number of internal crossing edges plus exposed ports.
    code = {v: 1 << i for i, v in enumerate(h)}
    masks = [code[u] | code[v] for u, v in h.edges]
    for s in range(1, 1 << len(h)):
        if s.bit_count() > 1:
            assert 3 * s.bit_count() - 2 * sum(s & e == e for e in masks) >= 4
    short = nx.Graph()
    short.add_nodes_from(h)
    short.add_edges_from((u, v) for u, v in h.edges
                         if nx.shortest_path_length(nx.restricted_view(h, [], [(u, v)]),
                                                    u, v) <= 4)
    assert nx.is_connected(short)
    print("piece", len(h), expected, "denied caps", [k for k, v in outcomes.items() if v is None])


def instance(side, yes):
    """side=0 is a two-piece test, 1 uses K5, otherwise take a square torus."""
    templates = blocks()
    graph = nx.Graph()

    def add(i):
        h, p = templates[i]
        names = {v: j + len(graph) for j, v in enumerate(h)}
        graph.update(nx.relabel_nodes(h, names))
        return [names[v] for v in p]

    x = add(2)
    if yes:
        x[1], x[2] = x[2], x[1]
    if not side:
        graph.add_edges_from(zip(x, add(1)))
    else:
        base = nx.complete_graph(5) if side == 1 else nx.grid_2d_graph(side, side, periodic=True)
        assert nx.edge_connectivity(base) == 4
        ports = {u: add(0) for u in base}
        removed = list(nx.maximal_matching(base))[:2]
        for j, (u, v) in enumerate(removed):
            base.remove_edge(u, v)
            a, b, c, d = add(1)
            graph.add_edges_from([(ports[u].pop(), a), (ports[v].pop(), b),
                                  (c, x[2*j]), (d, x[2*j+1])])
        for u, v in base.edges:
            graph.add_edge(ports[u].pop(), ports[v].pop())
        assert all(not entries for entries in ports.values())
    shuffled = list(graph)
    Random(982 + side).shuffle(shuffled)
    return nx.relabel_nodes(graph, dict(zip(graph, shuffled)))


def signed_replay(graph, yes, numbered):
    from classical_selector_comparisons_on_coupled_flows import SelectorSystem
    from coupled_flows_from_the_numbered_prism_marker import CoupledGuard
    from tripartite_prism_groups_on_a_cubic_torus import build, forward, signs

    m = graph.number_of_edges()
    vertices = list(graph)
    incidence = {v: [] for v in vertices}
    for i, (u, v) in enumerate(sorted(graph.edges), 1):
        incidence[u].append(i)
        incidence[v].append(i)
    n, rows = build(2 * m, [c for v in vertices for t in (0, m)
                            for c in signs(tuple(t + j for j in incidence[v]), 0)])
    rows += tuple((i, i+m) for i in range(1, m+1))
    for inv in ((False, True) if numbered else (None,)):
        r = (CoupledGuard(forward(n, rows, inv)) if numbered
             else CoupledGuard.from_clauses(rows))
        assert r.unit == 55902 ** (2 * len(graph))
        system = SelectorSystem(r)
        dim = len(graph) + 2
        assert system.density() == (3*m, dim, 3*dim - 3)
        if len(graph) == 18:
            assert system.core.rank == m and system.network.ranks == (m,)
        marker = FourPortMarker(r)
        colors = marker.colors
        assert (colors is not None) == yes
        assert marker.floor_bit(Random(901)) == int(yes)
        if numbered:
            assert r.guard.inverted == inv
            r.selection(None)
        if yes:
            values = [colors[e] for e in r.edges]
            if numbered:
                r.selection(values)
            else:
                r.lift(values, r.unit-1)
        print("signed", len(graph), yes, inv, n, len(rows), system.density(),
              len(r.guard.triples) if numbered else "clauses only", flush=True)
        del r


def main():
    # The caller creates only inter-block edges and hinges with distinct ends.
    # The standalone kernel also accepts loops and parallel wires.
    a, b = (0, 0), (1, 0)
    loops = {(0, 1): [a, a]}
    assert kernel_flow(loops) == {(0, 1): 3}
    assert kernel_flow(loops | {(1, 2): [a, b]}) is None
    wires = loops | {(2, i): [a, b] for i in range(3)}
    colors = kernel_flow(wires)
    assert colors[0, 1] == 3 and {colors[2, i] for i in range(3)} == {1, 2, 3}
    # Neither a refusal on a positive nor an exact NO can be used for the other.
    assert recovered_coloring(hull(nx.petersen_graph())) is None
    for positive in (nx.desargues_graph(), hull(nx.desargues_graph())):
        try:
            recovered_coloring(positive)
        except Outside:
            pass
        else:
            raise AssertionError("recheck coverage on the bipartite base")
    for x in product([0, 1], repeat=4):
        allowed = any(x[a] != x[b] and x[c] != x[d]
                      for a, b, c, d in [(0, 1, 2, 3), (1, 2, 3, 0)])
        assert allowed == (sum(x) == 2)
    pieces = blocks()
    for (g, p), expected in zip(pieces, [(0, 1, 5, 6), (2, 2, 0, 0), (0, 0, 2, 2)]):
        check_piece(g, p, expected)
    assert not nx.check_planarity(pieces[0][0])[0]
    counts = trap_counts(*pieces[0])
    print("odd traps by mask", counts)
    assert all(6 * bad >= total > 0 for bad, total in counts.values())
    for side in (0, 1, 4, 8):
        for yes in (False, True):
            graph = instance(side, yes)
            assert nx.girth(graph) == 5
            parts = short_parts(graph)
            sites = 5 if side == 1 else side * side
            assert sorted(map(len, parts)) == sorted([8] * (1 + int(side > 0)) +
                                                     [10] + [18] * sites)
            stats = {}
            colors = solve(graph, stats=stats)
            assert (colors is not None) == yes
            if yes and side:
                assert stats["switches"] > 0
            print("graph", len(graph), yes, stats, flush=True)
            if side != 8:
                big = hull(graph)
                names = list(big)
                Random(75).shuffle(names)
                big = nx.relabel_nodes(big, dict(zip(big, names)))
                try:
                    decide(big)
                except Outside:
                    pass
                else:
                    raise AssertionError("check for a new baseline")
                answer = recovered_coloring(big)
                assert (answer is not None) == yes
                if yes:
                    assert valid(big, answer)
                print("Petersen lift", len(big), yes)
                if "--signed" in argv and side == 0:
                    signed_replay(big, yes, False)
            if "--signed" in argv and side in (0, 1):
                signed_replay(graph, yes, side == 0)


if __name__ == "__main__":
    main()
