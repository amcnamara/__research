"""Check weighted cactus pinnings, theta tensor obstructions, disk orders and tube bounds."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from cactus_tensor_ports import cycle_states
from check_input_pivots_for_projective_witness_tensors import literal_test, scramble
from check_tree_contractions_of_planar_exact_cover_packets import change_leg, color_sets, compiled_word, source_rows, tube
from projective_edge_bases_for_planar_packets import basis_representatives
from typical_projective_scores_of_three_cnf import bounded_occurrence_core
from weighted_cactus_and_theta_exact_cover import CactusBlock, disk_theta_certificate, disk_theta_word, theta_graph


def direct_table(g, equalities, weights, prime):
    edges = list(g.edges)
    boundary, count = {}, 0
    for v in g:
        boundary[v] = tuple(range(count, count+3-g.degree(v)))
        count += 3-g.degree(v)
    terms, ways = defaultdict(int), Counter()
    order = sorted(equalities)
    for bits in product((0, 1), repeat=len(order)):
        x = dict(zip(order, bits))
        base = sum(x[v] << i for v in order for i in boundary[v])
        options = []
        for v in g.nodes-equalities:
            wanted = 1-sum(x[w] for w in g[v])
            if wanted == 0:
                options.append((0,))
            elif wanted == 1 and boundary[v]:
                options.append(tuple(1 << i for i in boundary[v]))
            else:
                break
        else:
            value = prod(weights[e][x[a if a in x else b]] for e, (a, b) in enumerate(edges)) % prime
            for choices in product(*options):
                word = base+sum(choices)
                ways[word] += 1
                terms[word] = (terms[word]+value) % prime
    return {w: t for w, t in terms.items() if t}, ways, boundary, count


def parity_frames(table, arity, p):
    frames = basis_representatives(p)
    def visit(i, values):
        if i == arity:
            return int(len({w.bit_count() % 2 for w, t in enumerate(values) if t}) <= 1)
        return sum(visit(i+1, change_leg(values, i, m, p)) for m in frames)
    return visit(0, [table.get(w, 0) for w in range(1 << arity)])


def chain_of_cycles(lengths):
    g, offset, previous = nx.Graph(), 0, None
    for size in lengths:
        g.add_edges_from((offset+j, offset+(j+1) % size) for j in range(size))
        if previous is not None:
            g.add_edge(previous, offset)
        previous = offset+1
        offset += size
    return g


def check_cacti(rng):
    cases = []
    for g in nx.graph_atlas_g():
        if len(g) >= 4 and nx.is_connected(g) and nx.is_bipartite(g) and max(dict(g.degree).values()) <= 3:
            if len(g.edges) >= len(g) and all(len(block) <= 2 or len(g.subgraph(block).edges) == len(block)
                                              for block in nx.biconnected_components(g)):
                cases.append(g)
    cases.extend(chain_of_cycles(s) for s in ((4, 4), (4, 6), (6, 4, 4), (6, 6, 6)))
    for k in (2, 3):
        g = nx.cycle_graph(2*k)
        for i in range(k):
            w = 2*k+3*i
            g.add_edges_from([(2*i, w), (w, w+1), (w, w+2)])
        cases.append(g)
    counts = Counter()
    for g in cases:
        for equalities in color_sets(g):
            block = CactusBlock(g, equalities)
            weights = [(rng.randrange(1, 17), rng.randrange(1, 17)) for _ in g.edges]
            table, ways, _, _ = direct_table(g, equalities, weights, 17)
            assert set(ways.values()) == {1} and set(table) == set(ways)
            pure = len({w.bit_count() % 2 for w in table}) == 1
            assert (block.parity_solution() is not None) == pure
            pins, (a, b) = block.equality_minor()
            assert (a ^ b).bit_count() >= 3 and (a & pins) == (b & pins)
            assert {w for w in table if (w & pins) == (a & pins)} == {a, b}
            counts[pure] += 1
    for size in (4, 6):
        g = nx.cycle_graph(size)
        table, _, boundary, _ = direct_table(g, set(range(0, size, 2)), [(1, 2)]*size, 3)
        assert {tuple(w >> boundary[v][0] & 1 for v in range(size)) for w in table} == set(cycle_states(size//2))
        assert parity_frames(table, size, 3) == 0
    return sorted(counts.items())


def unique_pair_slices(table, coords, forbidden):
    i, j = coords
    slices = defaultdict(set)
    for w in table:
        pair = (w >> i & 1, w >> j & 1)
        slices[w & ~((1 << i) | (1 << j))].add(pair)
    return (all(len(s) == 1 for s in slices.values()) and
            set.union(*slices.values()) == set(product((0, 1), repeat=2))-{forbidden})


def double_disk(g):
    doubled = nx.disjoint_union(g, g)
    n = len(g)
    mapping = {v: i for i, v in enumerate(g)}
    doubled.add_edges_from((mapping[v], n+mapping[v]) for v in g if g.degree(v) == 2)
    return doubled


def check_disk_thetas(rng):
    tested, pairs, frames = 0, 0, []
    for r, s in product(range(1, 5), repeat=2):
        g, paths = theta_graph((1, 2*r+1, 2*s+1))
        hub = g.copy()
        hub.add_edges_from([(-1, v) for v in g if g.degree(v) == 2])
        doubled = double_disk(g)
        assert nx.check_planarity(hub)[0] and nx.check_planarity(doubled)[0]
        assert all(d == 3 for _, d in doubled.degree) and nx.is_bipartite(doubled)
        ref = {w for bits in product((0, 1), repeat=r+s)
               if (w := disk_theta_word(bits[:r], bits[r:])) is not None}
        cert = disk_theta_certificate(r, s)
        assert all(w in ref for w in cert)
        if max(r, s) >= 2:
            assert {sum(w) % 2 for w in cert} == {0, 1}
            assert all(not any(w != u and all(a <= b for a, b in zip(w, u)) for u in ref) for w in cert)
        for equalities in color_sets(g):
            directed = [path if path[0] in equalities else path[::-1] for path in paths[1:]]
            weights = [(rng.randrange(1, 7), rng.randrange(1, 7)) for _ in g.edges]
            table, ways, boundary, arity = direct_table(g, equalities, weights, 7)
            assert set(ways.values()) == {1}
            order = [boundary[v][0] for path in directed for v in path[1:-1]]
            assert {tuple(w >> i & 1 for i in order) for w in table} == ref
            for y, x in zip(order[::2], order[1::2]):
                assert unique_pair_slices(table, (x, y), (1, 1))
                pairs += 1
            maximal = [w for w in table if not any(u != w and (w & u) == w for u in table)]
            if max(r, s) >= 2:
                assert {w.bit_count() % 2 for w in maximal} == {0, 1}
            else:
                assert len(table) == 3 and {w.bit_count() for w in table} == {0, 2}
                a, b = [w for w in table if w]
                assert not (a & b) and (a | b) not in table
            if (r, s) in ((1, 1), (1, 2)) and 0 in equalities:
                mod3, _, _, _ = direct_table(g, equalities, [(1, 2)]*len(g.edges), 3)
                found = parity_frames(mod3, arity, 3)
                assert found == int(r == s == 1)
                frames.append((arity, 6**arity, found))
            tested += 1
    for lengths in ((2, 2, 2), (2, 2, 4), (2, 4, 4), (3, 3, 3), (3, 3, 5)):
        g, _ = theta_graph(lengths)
        g.add_edges_from([(-1, v) for v in list(g) if g.degree(v) == 2])
        assert not nx.check_planarity(g)[0]
    return tested, pairs, frames


def check_other_thetas(rng):
    g, _ = theta_graph((2, 2, 2))
    cases = 0
    for equalities in color_sets(g):
        for k in range(20):
            weights = [(rng.randrange(1, 7), rng.randrange(1, 7)) for _ in g.edges]
            if k == 0:
                weights = [(1, 1) for _ in g.edges]
            if k == 1 and 0 in equalities:
                weights = [(1, 1) for _ in g.edges]
                e = next(i for i, pair in enumerate(g.edges) if 0 in pair)
                weights[e] = (1, 6)
            table, _, _, arity = direct_table(g, equalities, weights, 7)
            if 0 in equalities:
                assert set(table) <= {0, 7} and table[7] != 0
                if k == 0:
                    assert table == {0: 2, 7: 1}
                if k == 1:
                    assert table == {7: 1}
                if 0 in table:
                    values = [table.get(w, 0) for w in range(8)]
                    values = change_leg(values, 0, (pow(table[0], -1, 7), 0, 0, pow(table[7], -1, 7)), 7)
                    for i in range(arity):
                        values = change_leg(values, i, (1, 1, 1, -1), 7)
                    assert values == [2 if w.bit_count() % 2 == 0 else 0 for w in range(8)]
            else:
                assert set(table) == {1, 2, 4}
            cases += 1
    g, paths = theta_graph((2, 4, 4))
    for equalities in color_sets(g):
        weights = [(rng.randrange(1, 7), rng.randrange(1, 7)) for _ in g.edges]
        table, ways, boundary, _ = direct_table(g, equalities, weights, 7)
        assert set(ways.values()) == {1}
        if 0 not in equalities:
            assert sorted(w.bit_count() for w in table) == [2, 2, 3]
            assert all(not (a & b) for a, b in combinations(table, 2))
        else:
            z = boundary[paths[0][1]][0]
            assert len(table) == 6
            for path in paths[1:]:
                y, c, w = [boundary[v][0] for v in path[1:-1]]
                assert unique_pair_slices(table, (c, y), (1, 1))
                assert unique_pair_slices(table, (c, w), (1, 1))
                assert unique_pair_slices(table, (z, c), (0, 1))
            aligned = {w ^ (1 << z) for w in table}
            assert all((u & v) not in (u, v) for u, v in combinations(aligned, 2))
            assert {w.bit_count() % 2 for w in aligned} == {0, 1}
        cases += 1
    return cases


def tube_shapes(rng):
    def neighbors(v):
        y, x = v
        return [(y, (x-1) % 6), (y, (x+1) % 6), (y+(1 if (x+y) % 2 == 0 else -1), x)]
    start = (0, 0)
    endpoints = Counter(c for a in neighbors(start) for b in neighbors(a) if b != start
                        for c in neighbors(b) if c != a)
    assert max(endpoints.values()) == 2 and sum(endpoints.values()) == 12
    topologies = []
    for a, b, c in product(range(1, 9), repeat=3):
        if a <= b <= c and a % 2 == b % 2 == c % 2 and a+b >= 6 and a+b+c-1 <= 9:
            topologies.append((a, b, c))
    assert topologies == [(2, 4, 4), (3, 3, 3)]
    g, sets, chosen = tube(35)
    assert len(sets) == 111 > 12*9 and all(sum(v in chosen for v in g[w]) == 1 for w in g.nodes-sets)
    edges, rows = source_rows(g, sets)
    compiled, n, _ = bounded_occurrence_core(rows, len(edges))
    bits = {i: int(bool(chosen.intersection(e))) for i, e in enumerate(edges, 1)}
    word = compiled_word(rows, compiled, n, bits)
    names = range(1, n+1)
    signed, labels, _, signs = scramble(compiled, names, {v: (1, 1) for v in names}, rng)
    assert n == 15648 and literal_test(signed, {labels[v]: word[v] ^ int(signs[v] < 0) for v in names})
    return sorted(endpoints.items()), topologies, n


if __name__ == "__main__":
    rng = Random(2026112909)
    print("cactus controls by parity feasibility", check_cacti(rng))
    print("disk theta signings, adjacent slice spaces and frame orbits", check_disk_thetas(rng))
    print("other theta orientation and weight controls", check_other_thetas(rng))
    print("three-step endpoint counts, nonsquare theta sizes, physical sites", tube_shapes(rng))
