"""At a fixed boundary of the cut, all four private and shared marks are attained."""

from collections import Counter
from fractions import Fraction
from itertools import product
from types import SimpleNamespace

import networkx as nx

from check_long_reused_checks_on_planar_prism_matching_grids import skeleton
from check_signed_two_use_matchings_on_both_prism_shores import rejected
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import chain, small_cuts
from learning_pfaffian_signs_on_actual_matchings import perfect_matchings
from planar_matchings_with_parities_on_reused_prism_ports import edge, reduce_equations
from recovering_many_planar_matching_attachments_from_prism_parity_rows import Star, keys
from recovering_three_edge_matching_attachments_on_numbered_prism_shores import (
    ODD, ThreeShore, three_shores,
)


PRIVATE = [(0, 1), (2, 3), (4, 5)]
SHARED = (1, 2)
PORTS = [0, 8, 13]


def block():
    g = nx.circular_ladder_graph(7)
    assert sorted(g[7]) == PORTS
    g.remove_node(7)
    return g


def census():
    g = block()
    edges = keys(g)
    groups = Counter()
    words = []
    for s in ODD:
        live = sorted(set(g)-{v for i, v in enumerate(PORTS) if s >> i & 1})
        keep = [e for e in edges if all(v in live for v in e)]
        reduced = [(live.index(v), live.index(w)) for v, w in keep]
        for mask in perfect_matchings(len(live), reduced):
            m = {e for i, e in enumerate(keep) if mask >> i & 1}
            y, z = len(m.intersection(PRIVATE)) % 2, int(SHARED in m)
            groups[s, y, z] += 1
            words.append((s, m, y))
    assert [[groups[s, y, z] for y, z in product((0, 1), repeat=2)] for s in ODD] == [
        [5, 4, 3, 1], [3, 0, 5, 0], [3, 2, 2, 1], [0, 1, 0, 0]]
    cols = [[int(e in m) for _, m, _ in words] for e in edges]
    cols += [[s >> j & 1 for s, _, _ in words] for j in range(3)]
    ys = [y for _, _, y in words]
    for c in cols:
        assert len(set(zip(c, ys, strict=True))) == 4
    for a, b in product(cols+[[0]*len(ys)], repeat=2):
        assert len({x ^ w ^ y for x, w, y in zip(a, b, ys, strict=True)}) == 2
    print("attained boundary and mark counts", [groups[s, y, z] for s in ODD for y,z in product((0, 1), repeat=2)])


def fixture(t):
    base, rings = skeleton(t)
    chosen = [rings[0, j][1] for j in range(t)]
    remaining = sorted(set(base)-set(chosen))
    assert not base.subgraph(chosen).number_of_edges()
    assert nx.is_connected(base.subgraph(remaining))
    g = nx.Graph()
    ports = {}
    for j, v in enumerate(remaining):
        inside = list(range(3*j, 3*j+3))
        nx.add_cycle(g, inside)
        for w, k in zip(sorted(base[v]), inside, strict=True):
            ports[v, w] = k
    blocks = []
    for j, v in enumerate(chosen):
        leaf = block()
        row = {u: 3*len(remaining)+13*j+d for d, u in enumerate(sorted(leaf))}
        blocks.append(row)
        g.add_edges_from((row[u], row[w]) for u, w in leaf.edges)
        north, _, south, _ = rings[0, j]
        outside, = set(base[v]) - {north, south}
        for u, w in zip(PORTS, (outside, north, south), strict=True):
            ports[v, w] = row[u]
    g.add_edges_from((ports[v, w], ports[w, v]) for v, w in base.edges)
    assert set(g) == set(range(12*t*t+10*t)) and nx.check_planarity(g)[0]
    shores = [s for s, _ in three_shores(g) if len(s) == 13]
    assert set(shores) == {frozenset(b.values()) for b in blocks}
    return g, blocks

def typed(t, change):
    assert t >= 4 and t % 2 == 0
    graph, blocks = fixture(t)
    prism = nx.circular_ladder_graph(2*((len(graph)+5)//6))
    law = SimpleNamespace(n=len(prism), ends=list(prism.edges))
    color = nx.bipartite.color(prism)
    old = sum(color[x] << x for x in prism)
    comparisons, private, shared = [], [[] for _ in range(t)], []
    for side in (0, 1):
        def start(v):
            return len(prism)+12*v+(0 if color[law.ends[v][0]] ^ side else 5)
        nominated = {}
        for j in range(t):
            row = blocks[j]
            for v, w in PRIVATE:
                nominated[row[v]] = row[w]
                private[j].append(start(row[v])+4)
            nominated[row[1]] = row[2]
            shared.append(start(row[1])+4)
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

def total(t, y):
    return ((12 if y else 18) * 18**(t-1) + (8 if y else 4) * 4**(t-1)) * 2**(2*t*t-2*t)


def check():
    census()
    for t in (4, 6):
        law, old, rows = typed(t, 0)
        weights = []
        for i in (0, 1):
            x = old if not i else old ^ ((1 << law.n)-1)
            s = ThreeShore(law, x, rows, limit=2)
            model = s.join
            assert s.rank == t+1 and model.order == 13 and model.price == 2 and model.width == 1
            assert len(model.leaves) == t and all(l.rank == 1 for l in model.leaves)
            assert s.constant == 3**(len(law.ends)-len(s.graph)) and model.count == total(t, i)
            weights.append(s.mass())
            assert len(small_cuts(s.graph)) == 2
            labels, target, rank = reduce_equations(s.graph, s.ports.taps, s.constraints)
            assert "budget" in rejected(lambda: Star(s.graph, labels, target, rank, t+1))
            assert "no chain" in rejected(lambda: chain(s.graph, labels, t))
            triples = [tuple(row[7] for row in leaf.transforms(set())) for leaf in model.leaves]
            assert sum(a == 0 for a, _ in triples) == i
            print("side, shore, services, attachments, rank, price, weight, triple characters",
                  t, i, len(s.graph), len(model.leaves), s.rank, model.price, s.mass(), triples)
        _, _, changed = typed(t, 1)
        assert sum(a != b for a, b in zip(rows, changed, strict=True)) == 1
        assert all(x[:2] == y[:2] for x, y in zip(rows, changed, strict=True))
        if t == 4:
            assert ThreeShore(law, old, changed, limit=2).mass() == weights[1]
        p = Fraction(weights[1], sum(weights))
        print("ground XOR before and after", p, 1-p)
        assert Fraction(2, 5) < p < Fraction(201, 500)


if __name__ == "__main__":
    check()
