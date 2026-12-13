"""Independent measured ladder substitutions on a three-edge-connected grid core."""

from collections import Counter
from itertools import product
from fractions import Fraction
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_long_reused_checks_on_planar_prism_matching_grids import skeleton
from check_signed_two_use_matchings_on_both_prism_shores import rejected
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import (
    chain, small_cuts,
)
from learning_pfaffian_signs_on_actual_matchings import perfect_matchings
from planar_matchings_with_parities_on_reused_prism_ports import edge, reduce_equations
from recovering_many_planar_matching_attachments_from_prism_parity_rows import (
    AttachedShore, Star, keys,
)


PRIVATE = [(0, 1), (2, 3), (4, 5)]
SHARED = (5, 11)
RUNG = (0, 6)


def ladder():
    edges = keys(nx.circular_ladder_graph(6))
    matches = perfect_matchings(12, edges)
    mask = sum(1 << edges.index(e) for e in PRIVATE)
    signal = [((m & mask).bit_count() % 2) for m in matches]
    columns = [[m >> i & 1 for m in matches] for i in range(len(edges))] + [[0]*len(matches)]
    for a, b in product(columns, repeat=2):
        assert len({x ^ y ^ z for x, y, z in zip(a, b, signal, strict=True)}) == 2
    groups = Counter((m >> edges.index(RUNG) & 1, y, m >> edges.index(SHARED) & 1)
                     for m, y in zip(matches, signal, strict=True))
    assert [groups[key] for key in product((0, 1), repeat=3)] == [6, 1, 3, 2, 1, 4, 2, 1]
    for i in range(len(edges)):
        assert {(m >> i & 1, y) for m, y in zip(matches, signal, strict=True)} == set(product((0, 1), repeat=2))
    return groups


def graph_fixture(t):
    base, rings = skeleton(t)
    graph = nx.Graph()
    sockets = {}
    for v in base:
        vertices = [3*v+i for i in range(3)]
        nx.add_cycle(graph, vertices)
        for w, x in zip(sorted(base[v]), vertices, strict=True):
            sockets[v, w] = x
    breaks = {edge(*rings[0, j][:2]): j for j in range(t)}
    for v, w in keys(base):
        a, b = sockets[v, w], sockets[w, v]
        if (v, w) not in breaks:
            graph.add_edge(a, b)
            continue
        start = 12*t*t + 12*breaks[v, w]
        graph.add_edges_from((start+i, start+j) for i, j in keys(nx.circular_ladder_graph(6))
                             if (i, j) != RUNG)
        graph.add_edges_from(((a, start), (b, start+6)))
    assert all(graph.degree[x] == 3 for x in graph) and nx.is_connected(graph)
    assert nx.check_planarity(graph)[0]
    return graph


def typed(t, change):
    assert t >= 4 and t % 2 == 0
    graph = graph_fixture(t)
    prism = nx.circular_ladder_graph(len(graph)//3)
    law = SimpleNamespace(n=len(prism), ends=list(prism.edges))
    color = nx.bipartite.color(prism)
    old = sum(color[x] << x for x in prism)
    comparisons, private, shared = [], [[] for _ in range(t)], []
    for side in (0, 1):
        def start(v):
            return len(prism)+12*v+(0 if color[law.ends[v][0]] ^ side else 5)
        nominated = {}
        for j in range(t):
            i = 12*t*t + 12*j
            for v, w in PRIVATE:
                nominated[v+i] = w+i
                private[j].append(start(v+i)+4)
            nominated[11+i] = 5+i
            shared.append(start(11+i)+4)
        ports = {}
        for v in graph:
            a = nominated.get(v, min(graph[v]))
            nominated[v] = a
            order = sorted(set(graph[v])-{a})+[a]
            for w, d in zip(order, (5, 6, 3), strict=True):
                ports[v, w] = start(v)+d
        for v, w in keys(graph):
            places = [ports[v, w], ports[w, v]]
            if (nominated[v] == w) ^ (nominated[w] == v):
                u = v if nominated[v] == w else w
                places.append(len(prism)+12*u+int(not (color[law.ends[u][0]] ^ side)))
            comparisons.append((0, sum(1 << x for x in places), 0))
    shift, probe = [v for v in prism if not color[v]][:2]
    private[0].append(shift)
    rows = comparisons + [(0, sum(1 << x for x in check), 1 ^ (change if not j else 0))
                          for j, check in enumerate(private)]
    rows.append((0, sum(1 << x for x in shared), 0))
    assert not any(mask >> probe & 1 for _, mask, _ in rows)
    assert sum(mask.bit_count() for _, mask, _ in rows) == sum(mask for _, mask, _ in rows).bit_count()
    return law, old, rows

def mass(t, y):
    return ((8 if y else 12) * 12**(t-1) + 2**t) * 2**(2*t*t-t)


def examples():
    print("cut service, local mark, shared mark", dict(ladder()))
    for t in (4, 6):
        law, old, rows = typed(t, 0)
        for shore in (0, 1):
            x = old if not shore else old ^ ((1 << law.n) - 1)
            s = AttachedShore(law, x, rows, limit=2)
            assert s.mass() == mass(t, shore)
            assert s.rank == t+1 and s.join.price == 2 and s.join.width == 1
            assert len(s.join.leaves) == t and all(l.rank == 1 for l in s.join.leaves)
            assert len(small_cuts(s.graph)) == 2*t+2
            labels, target, rank = reduce_equations(s.graph, s.ports.taps, s.constraints)
            assert "no chain" in rejected(lambda: chain(s.graph, labels, t-3))
            print("side, shore, vertices, old rank, price, mass, first two transforms",
                  t, shore, len(s.graph), s.rank, s.join.price, s.mass(),
                  [l.transforms(set()) for l in s.join.leaves[:2]])
            if t == 4 and not shore:
                assert "budget" in rejected(lambda: Star(s.graph, labels, target, rank, 1))
                assert any(min(v) < 0 for l in s.join.leaves for v in l.transforms(set()))
                # A signed row operation and arbitrary additions of matching degrees preserve the law.
                rng = Random(55301)
                potential = {v: rng.randrange(1 << rank) for v in s.graph}
                def mix(bits):
                    return bits ^ (bits >> 1)
                mixed = {e: mix(y) ^ potential[e[0]] ^ potential[e[1]] for e, y in labels.items()}
                rhs = mix(target)
                for x in potential.values():
                    rhs ^= x
                alternate = Star(s.graph, mixed, rhs, rank, 2)
                assert alternate.count == s.join.count
                print("mixed labels", alternate.price, alternate.count)
        _, _, changed = typed(t, 1)
        assert sum(a != b for a, b in zip(rows, changed, strict=True)) == 1
        assert all(x[:2] == y[:2] for x, y in zip(rows, changed, strict=True))
        if t == 4:
            assert AttachedShore(law, old, changed, limit=2).mass() == mass(t, 1)
        low = Fraction(mass(t, 1), mass(t, 0)+mass(t, 1))
        assert Fraction(2, 5) < low < Fraction(401, 1000)
        print("ground XOR before and after", low, 1-low)


if __name__ == "__main__":
    examples()
