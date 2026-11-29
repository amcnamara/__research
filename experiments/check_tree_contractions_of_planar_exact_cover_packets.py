"""Verify tree pinnings, boundary basis orbits, short cycle counts and exact cyclic scores."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from average_and_pointwise_projective_support import registered_prime
from check_input_pivots_for_projective_witness_tensors import forbid, literal_test, rank, scramble
from check_signed_degree_factor_prediction import packet
from projective_edge_bases_for_planar_packets import basis_representatives
from tree_contractions_of_planar_exact_cover_packets import CubicTree, cyclic_core_score, cyclic_padded_score
from typical_projective_scores_of_three_cnf import bounded_occurrence_core, ternary_padded_formula


def color_sets(g):
    colors = nx.bipartite.color(g)
    first = {v for v in g if colors[v] == 0}
    return first, set(g)-first


def tree_checks(rng):
    kinds, minors, cut_checks = Counter(), 0, 0
    for n in range(2, 11):
        for g in nx.nonisomorphic_trees(n):
            if max(dict(g.degree).values()) > 3:
                continue
            for equalities in color_sets(g):
                tree = CubicTree(g, equalities)
                weights = [(rng.randrange(1, 17), rng.randrange(1, 17)) for _ in g.edges]
                table = tree.table(weights, 17)
                parities = {w.bit_count() % 2 for w in table}
                cover = tree.parity_cover()
                assert (cover is not None) == (len(parities) == 1)
                if cover is not None:
                    assert all(len(set(g[v]) & cover) % 2 for v in equalities)
                pins, (a, b) = tree.equality_minor()
                assert a & pins == b & pins and (a ^ b).bit_count() >= 3
                assert {w for w in table if w & pins == a & pins} == {a, b}
                for edge in tree.edges:
                    cut = g.copy()
                    cut.remove_edge(*edge)
                    side = nx.node_connected_component(cut, edge[0])
                    mask = sum(1 << (e-len(tree.edges)) for v in side
                               for e, w in tree.ports[v] if w is None)
                    rows = sorted({u & mask for u in table})
                    cols = sorted({u & ~mask for u in table})
                    assert rank([[table.get(x | y, 0) for y in cols] for x in rows], 17) == 2
                    cut_checks += 1
                # Each term besides i=j in the chosen matchgate identity must vanish.
                diff = a ^ b
                i = diff & -diff
                for j in range(tree.arity):
                    bit = 1 << j
                    if bit & diff and bit != i:
                        assert a ^ i ^ bit not in table and b ^ i ^ bit not in table
                kinds[len(parities)] += 1
                minors += 1
    return sorted(kinds.items()), minors, cut_checks


def change_leg(values, pos, matrix, p):
    updated = values.copy()
    step = 1 << pos
    a, b, c, d = matrix
    for start in range(0, len(values), 2*step):
        for i in range(start, start+step):
            lo, hi = values[i], values[i+step]
            updated[i] = (a*lo+b*hi) % p
            updated[i+step] = (c*lo+d*hi) % p
    return updated


def orbit_checks():
    p = 3
    frames = basis_representatives(p)
    samples = [(nx.path_graph(2), {0}), (nx.path_graph(3), {0, 2}),
               (nx.star_graph(3), {0}), (nx.star_graph(3), {1, 2, 3})]
    receipts = []
    for g, equalities in samples:
        tree = CubicTree(g, equalities)
        raw = tree.table([(1, 2) for _ in tree.edges], p)
        size = 1 << tree.arity
        translated = {frozenset(w ^ flip for w in raw) for flip in range(size)}
        count = 0
        def visit(pos, values):
            nonlocal count
            if pos == tree.arity:
                support = frozenset(i for i, a in enumerate(values) if a)
                if len({i.bit_count() % 2 for i in support}) == 1:
                    assert support in translated
                    count += 1
                return
            for matrix in frames:
                visit(pos+1, change_leg(values, pos, matrix, p))
        visit(0, [raw.get(w, 0) for w in range(size)])
        assert bool(count) == (tree.parity_cover() is not None)
        receipts.append((tree.arity, len(frames)**tree.arity, count))
    # Three one-port equalities between a central W and three two-port W leaves.
    g = nx.Graph([(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6)])
    tree = CubicTree(g, {1, 2, 3})
    assert tree.parity_cover() == {0}
    table = tree.table([(1, 2)]*6, p)
    original = [table.get(w, 0) for w in range(1 << tree.arity)]
    transformed = original
    for leaf in (4, 5, 6):
        outward = [e-len(tree.edges) for e, w in tree.ports[leaf] if w is None]
        for pos, shift in zip(outward, (1, -1)):
            transformed = change_leg(transformed, pos, (1, shift, 0, 1), p)
    assert transformed == original
    return receipts


def six_panel(tag):
    return nx.Graph([((tag, 0, i), (tag, 1, (i+j) % 6)) for i in range(6) for j in (0, 1, 2)])


def source_rows(g, sets):
    edges = list(g.edges)
    scopes = {v: [] for v in g}
    for i, (a, b) in enumerate(edges, 1):
        scopes[a].append(i)
        scopes[b].append(i)
    rows = [r for v in g for r in packet(scopes[v], (0, 3) if v in sets else (1,))]
    return edges, rows


def compiled_word(rows, compiled, n, bits):
    word = {i: 0 for i in range(1, n+1)}
    for row, copies in zip(rows, compiled):
        for lit, clone in zip(row, copies):
            word[abs(clone)] = bits[abs(lit)]
    assert literal_test(rows, bits) and literal_test(compiled, word)
    return word


def tube(length):
    g = six_panel(-1)
    removed = (-1, 1, 0)
    attachments = sorted(g[removed])
    g.remove_node(removed)
    sets = {(-1, 0, i) for i in range(6)}
    chosen = {(-1, 0, 0), (-1, 0, 3)}
    for i in range(6):
        for j in range(length):
            g.add_edge((j, i), (j, (i+1) % 6))
            if (i+j) % 2 == 0:
                sets.add((j, i))
                if j+1 < length:
                    g.add_edge((j, i), (j+1, i))
    bottom = (1, 3, 5)
    for elem, i in zip(attachments, bottom):
        g.add_edge(elem, (0, i))
    incoming, = [i for elem, i in zip(attachments, bottom) if elem in chosen]
    for j in range(length):
        incoming = (incoming+3) % 6
        chosen.add((j, incoming))
    top = ("cap",)
    g.add_edges_from((top, (length-1, i)) for i in range(6) if (i+length-1) % 2 == 0)
    return g, sets, chosen


def tube_checks(rng):
    receipts = []
    for length in (1, 2, 10, 17, 32):
        g, sets, chosen = tube(length)
        t = 3*length+6
        assert nx.is_connected(g) and nx.check_planarity(g)[0] and nx.is_bipartite(g)
        assert len(sets) == len(g)-len(sets) == t and all(d == 3 for _, d in g.degree)
        assert all(sum(v in chosen for v in g[w]) == 1 for w in g.nodes-sets)
        squares = sum(comb(len(set(g[v]) & set(g[w])), 2) for v, w in combinations(sets, 2))
        assert squares == 7
        edges, rows = source_rows(g, sets)
        compiled, n, _ = bounded_occurrence_core(rows, len(edges))
        assert n == 141*t-3
        bits = {i: int(bool(chosen.intersection(edge))) for i, edge in enumerate(edges, 1)}
        word = compiled_word(rows, compiled, n, bits)
        names = range(1, n+1)
        signed, labels, _, signs = scramble(compiled, names, {v: (1, 1) for v in names}, rng)
        assert literal_test(signed, {labels[v]: word[v] ^ int(signs[v] < 0) for v in names})
        receipts.append((length, t, n, squares))
    return receipts


def cyclic_checks(rng):
    receipts = []
    for count in (2, 3, 7, 12):
        g = nx.compose_all([six_panel(i) for i in range(count)])
        for i in range(count):
            g.remove_edge((i, 0, 0), (i, 1, 0))
            g.add_edge((i, 0, 0), ((i+1) % count, 1, 0))
        sets = {v for v in g if v[1] == 0}
        assert nx.check_planarity(g)[0] and nx.is_connected(g)
        edges, rows = source_rows(g, sets)
        compiled, n, _ = bounded_occurrence_core(rows, len(edges))
        names = range(1, n+1)
        p = registered_prime(n)
        signed, labels, _, signs = scramble(compiled, names, {v: (1, 1) for v in names}, rng)
        unit = {labels[v]: (1, 1) for v in names}
        assert cyclic_core_score(signed, unit, unit, p) == (2**count+1) % p
        idx = next(i for i, pair in enumerate(edges, 1) if pair[0][0] != pair[1][0])
        clone = next(abs(c) for row, copies in zip(rows, compiled) for lit, c in zip(row, copies)
                     if abs(lit) == idx)
        unit[labels[clone]] = (1, (-2**count) % p)[::signs[clone]]
        assert cyclic_core_score(signed, unit, unit, p) == 0
        checks = 0
        if count == 2:
            accepted = []
            for pick in combinations(sets, len(sets)//3):
                selected = set(pick)
                if all(sum(v in selected for v in g[w]) == 1 for w in g.nodes-sets):
                    bits = {j: int(bool(selected.intersection(e))) for j, e in enumerate(edges, 1)}
                    accepted.append(compiled_word(rows, compiled, n, bits))
            assert len(accepted) == 5
            for i in range(9):
                physical = {v: (rng.randrange(1, p), rng.randrange(1, p)) for v in names}
                if i >= 6:
                    physical[clone] = [(0, 1), (1, 0), (1, p-1)][i-6]
                scrambled = {labels[v]: physical[v][::signs[v]] for v in names}
                want = 0
                for word in accepted:
                    value = 1
                    for v in names:
                        value = value*physical[v][word[v]] % p
                    want = (want+value) % p
                assert cyclic_core_score(signed, scrambled, scrambled, p) == want
                checks += 1
        receipts.append((count, n, p, 2**count+1, checks))
    empty = [forbid((1, 2, 3 if i & 1 else 4), i) for i in range(8)]
    padded = ternary_padded_formula(empty, 4, 20**3, 3)
    assert cyclic_padded_score(padded, {v: (1, 1) for v in range(1, 20**3+1)}, registered_prime(4)) == 0
    return receipts


if __name__ == "__main__":
    rng = Random(112926)
    print("tree parity classes and equality minors", tree_checks(rng))
    print("boundary frame orbits", orbit_checks())
    print("tube length, sets, compiled sites, four-cycles", tube_checks(rng))
    print("cyclic blocks, compiled sites, field, words, nonuniform comparisons", cyclic_checks(rng))
