"""Independent Potts spin sums, completed physical words and native count projections."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from check_two_unresolved_edges_in_regular_half_clique_completions import complete_native_word
from parity_scores_at_five_row_junctions import COLD, thermal_table
from plane_four_switch_regular_completions import (
    PlaneCompletions, recover_bare_count, recover_ground_count, stretched_rows,
)
from sparse_signed_clauses_for_regular_completion_loss import SwitchWireColors, native_activities
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def potts_sum(g):
    endpoints = [(g.vertex[2*e], g.vertex[2*e+1]) for e in range(g.m)]
    return sum(3**sum(spins[a] == spins[b] for a, b in endpoints)
               for spins in product(range(4), repeat=g.vertices))


def all_graphs():
    simple = [g for g in nx.graph_atlas_g() if 2 <= len(g) <= 5 and g.number_of_edges() <= 8
              and nx.is_connected(g)]
    # Paired darts allow a bridge, a loop and multiple incidences at a shared face.
    return [PlaneCompletions(r) for r in (((0,), (1,)), ((0,1),), ((0,2), (3,1)),
                                         ((0,2,4), (1,5,3)))] + [
        PlaneCompletions.from_simple(g) for g in simple]


def geometry():
    rng = Random(801)
    factors = candidates = rotations = 0
    for g in all_graphs():
        total = 0
        assert len(g.forced) == 6*g.m and len(g.optional) == 4*g.m
        full = nx.Graph(g.forced | g.optional)
        assert nx.is_connected(full)
        assert all(full.degree(v) == (3 if v < g.terminals else 2) for v in range(g.n))
        for mode in range(1 << g.m):
            rings = g.rings(mode)
            assert all(len(c) % 4 == 0 for c in rings)
            components = g.components(mode)
            assert len(rings) == mode.bit_count() - g.vertices + 2*components
            total += 1 << len(rings)
            factor = g.factor(g.settings(mode))
            oriented = g.half_set(mode, [rng.randrange(2) for _ in rings])
            assert len(oriented) == g.n//2 and all(a not in oriented or b not in oriented for a, b in factor)
            if g.n <= 16:
                count = 0
                for subset in combinations(range(g.n), g.n//2):
                    chosen = set(subset)
                    count += all(a not in chosen or b not in chosen for a, b in factor)
                    candidates += 1
                assert count == 1 << len(rings)
            factors += 1
        assert total * (1 << g.vertices) == potts_sum(g)
        rotations += 1
    return rotations, factors, candidates


def source_histogram(rows, free, dummies):
    masks = literal_masks(rows)
    entries = Counter()
    for word in range(1 << free):
        raw = loss(masks, word)
        assert loss(masks, word | (((1 << dummies)-1) << free)) == raw
        entries[raw] += 1 << dummies
    return entries


def stretch_controls():
    changes = scores = clauses = 0
    for graph in (nx.cycle_graph(3), nx.diamond_graph(), nx.complete_graph(4)):
        g = PlaneCompletions.from_simple(graph)
        for length in range(1, 5):
            rows = stretched_rows(g, length)
            signs = Counter(v for row in rows for v in row)
            assert all(len(set(map(abs, row))) == 3 for row in rows)
            assert all(signs[v] == signs[-v] <= 4 for v in signs)
            assert max(signs) == (4*length-1)*g.m and len(rows) == 8*g.m*length
            clauses += len(rows)
            if graph.number_of_edges() == 3 and length <= 2:
                free, dummies = (2*length+1)*g.m, 2*(length-1)*g.m
                histogram = source_histogram(rows, free, dummies)
                changes += 2*(1 << free)*len(rows)
                for t in (F(1,2), COLD):
                    a, u = native_activities(True, t)
                    x = (1-a)/(1+a)
                    assert u == 1
                    expected = (1 << dummies)*(1+a)**(2*length*g.m) * g.length_polynomial(x**length)
                    assert sum(n*a**j for j, n in histogram.items()) == expected
                    scores += 1
        for x in (F(1,2), F(2,3), F(9,10)):
            values = [g.length_polynomial(x**l) for l in range(1, g.m+2)]
            assert recover_ground_count(g.m, x, values) == F(potts_sum(g), 1 << g.vertices)
            scores += len(values)
    return clauses, changes, scores


def residue(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def bare_controls():
    p = 1000000007
    active, idle = native_activities(False, COLD)
    assert [residue(x, 121) for x in thermal_table(False)] == [86,27,63,11]
    histograms = moments = 0
    for graph in (nx.cycle_graph(3), nx.cycle_graph(4), nx.diamond_graph()):
        g = PlaneCompletions.from_simple(graph)
        wires = SwitchWireColors(g)
        hs = [residue(h, p) for h in thermal_table(False)]
        powers = Counter()
        for word in range(1 << wires.sites):
            bits = {v: (word >> (v-1)) & 1 for v in range(1, wires.sites+1)}
            j, h = wires.error_counts(bits)
            assert j % 2 == h % 2 == 0
            values = Counter(sum(bits[abs(v)] ^ (v < 0) for v in row) for row in wires.rows)
            weight = prod(pow(hs[k], count, p) for k, count in values.items()) % p
            base = pow(hs[1]*hs[2], 4*g.m, p)
            root = weight * pow(base, -1, p) % p
            assert root == pow(residue(active, p), j, p)*pow(residue(idle, p), h, p) % p
            powers[root] += 1
            histograms += 1
        count = (g.m+1)**2
        sums = [sum(n*pow(w, k, p) for w, n in powers.items()) % p for k in range(count)]
        assert recover_bare_count(g.m, residue(active,p), residue(idle,p), sums, prime=p) == g.length_polynomial(1)
        moments += count
    # The same projector over the rationals, with a nonsymmetric independent pair of bases.
    active, idle = F(1,2), F(2,3)
    sizes = {(i,h): 1+i+2*h for i,h in product(range(0,5,2),repeat=2)}
    sums = [sum(n*(active**i * idle**h)**k for (i,h),n in sizes.items()) for k in range(9)]
    assert recover_bare_count(2,active,idle,sums) == sum(n for (i,_),n in sizes.items() if i==0)
    return histograms, moments


def physical():
    rng = Random(275)
    g = PlaneCompletions.from_simple(nx.cycle_graph(3))
    wires = SwitchWireColors(g)
    physical_rows = lifts = 0
    for length in (1,2):
        rows = stretched_rows(g, length)
        for decorated, anchor in product((False,True), (0,1)):
            _, last, blocks = print_native(rows, decorated)
            masks = literal_masks(row for block in blocks for row in block)
            for mode in range(1 << g.m):
                old = wires.color_word(g.settings(mode))
                bits = {v:old[v] for v in range(1,g.m+1)}
                for v in range(g.m+1,wires.sites+1):
                    for j in range(length):
                        bits[g.m+(v-g.m-1)*length+j+1] = old[v]
                for v in range(1+(2*length+1)*g.m, 1+(4*length-1)*g.m):
                    bits[v] = rng.randrange(2)
                word = sum(b << (v-1) for v,b in bits.items())
                full = lift_word(rows, word, decorated, anchor, False)
                assert full.bit_length() <= last and loss(masks, full) == 0
                physical_rows += len(masks)
                lifts += 1
    missing = g.factor(g.settings(3))
    chosen = g.half_set(3,[0]*len(g.rings(3)))
    word, dense_rows = complete_native_word(g.n, chosen, missing)
    return lifts, physical_rows, g.n, len(word)-1, dense_rows


if __name__ == "__main__":
    print("plane rotations, legal factors, direct half sets", geometry())
    print("balanced clauses, literal stretched evaluations, exact scores", stretch_controls())
    print("registered bare words, repeated native moments", bare_controls())
    print("sparse native words and rows, dense side, dense bits and clauses", physical())
