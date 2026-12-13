"""A connected growing graph, all edges attainable in the measured sector, many nonplanar parts."""

from fractions import Fraction
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_long_reused_checks_on_planar_prism_matching_grids import skeleton
from check_nonplanar_matching_signs_at_measured_prism_names import A_TEN, TEN
from check_signed_two_use_matchings_on_both_prism_shores import rejected
from learning_nonplanar_pfaffian_signs_only_on_the_measured_prism_sector import CorrectedShore
from learning_pfaffian_signs_on_actual_matchings import crossings, evaluate, perfect_matchings
from planar_matchings_with_parities_on_reused_prism_ports import PlaneShore, edge


def connect(t, side):
    base, rings = skeleton(t)
    graph = nx.Graph(TEN) if side == 0 else nx.circular_ladder_graph(5)
    chosen = set(A_TEN if side == 0 else [(i, 5+i) for i in range(5)])
    splice = (6, 7) if not side else (0, 5)
    sockets = {}
    for v in sorted(base):
        triple = [10+3*v+d for d in range(3)]
        nx.add_cycle(graph, triple)
        for w, a in zip(sorted(base[v]), triple, strict=True):
            sockets[v, w] = a
    breaks = {edge(*rings[0, j][:2]): j for j in range(t)}
    for v, w in sorted(edge(*e) for e in base.edges):
        a, b = sockets[v, w], sockets[w, v]
        if (v, w) not in breaks:
            chosen.add((a, b))
            graph.add_edge(a, b)
            continue
        if breaks[v, w]:
            block = nx.heawood_graph()
            start = len(graph)
            graph.add_edges_from((start+i, start+j) for i, j in block.edges)
            chosen.update((start+i, start+i+1) for i in range(0, 14, 2))
            x, y = start, start+1
        else:
            x, y = splice
        chosen.remove((x, y))
        graph.remove_edge(x, y)
        graph.add_edges_from(((a, x), (b, y)))
        chosen.update((edge(a, x), edge(b, y)))
    assert all(graph.degree[v] == 3 for v in graph) and nx.is_connected(graph)
    assert set(graph) == set(range(10+12*t*t+14*(t-1)))
    assert nx.is_perfect_matching(graph, chosen) and not nx.check_planarity(graph)[0]
    return graph, {u: v for a, b in chosen for u, v in ((a, b), (b, a))}


def received(t, bit):
    first, second = (connect(t, side) for side in (0, 1))
    count = len(first[0])
    prism = nx.circular_ladder_graph(2*((count+5)//6))
    colors = nx.bipartite.color(prism)
    old = sum(colors[v] << v for v in prism)
    law = SimpleNamespace(n=len(prism), ends=list(prism.edges()))
    rows = []
    for side, (graph, mate) in enumerate((first, second)):
        def start(i):
            return law.n + 12*i + (0 if colors[law.ends[i][0]] ^ side else 5)
        ports = {}
        for v in graph:
            order = sorted(set(graph[v]) - {mate[v]}) + [mate[v]]
            for u, digit in zip(order, (5, 6, 3), strict=True):
                ports[v, u] = start(v) + digit
        for u, v in sorted(edge(*e) for e in graph.edges):
            rows.append((0, (1 << ports[u, v]) ^ (1 << ports[v, u]), 0))
        if not side:
            form = sum(1 << (start(u)+4) for u, v in A_TEN[:3])
    assert sum(mask.bit_count() for _, mask, _ in rows) == sum(mask for _, mask, _ in rows).bit_count()
    rows.append((0, form, bit))
    return law, old, rows


def check():
    block = nx.heawood_graph()
    edges = sorted(edge(*e) for e in block.edges)
    matchings = perfect_matchings(14, edges)
    assert len(matchings) == 24 and not any(evaluate(crossings(edges), m) for m in matchings)
    assert all(sum(m >> i & 1 for m in matchings) == 8 for i in range(21))
    block.remove_edge(0, 1)
    assert not nx.check_planarity(block)[0]
    for t in (2, 4, 8):
        law, old, rows = received(t, 1)
        print("grid", t, "actual logical equations", len(rows))
    t = 2
    law, old, rows = received(t, 1)
    for side in (0, 1):
        x = old if not side else old ^ ((1 << law.n)-1)
        assert "nonplanar" in rejected(lambda: PlaneShore(law, x, rows))
        model = CorrectedShore(law, x, rows, failure=Fraction(1, 2**32), rng=Random(774+side), limit=1)
        expected = ((5, 11)[side] * 24**(t-1) * 2**(2*t*t-t+1)
                    * 3**(len(law.ends)-len(model.graph)))
        assert model.rank == 1-side and model.mass() == expected
        print("vertices, rank, integer weight", len(model.graph), model.rank, expected)
    rows[-1] = 0, rows[-1][1], 0
    assert "no affine" in rejected(lambda: CorrectedShore(
        law, old, rows, failure=Fraction(1, 2**32), rng=Random(672), limit=1))
    print("opposite sector failed the affine test")


if __name__ == "__main__":
    check()
