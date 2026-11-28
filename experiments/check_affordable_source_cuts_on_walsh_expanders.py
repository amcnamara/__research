"""Native row lifts, signed Walsh extrema, robust cuts and nonplanar precut enclosures."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

import networkx as nx

from affordable_source_cuts_on_walsh_expanders import (
    PER_EDGE, bent_bit, certified_log_from_minimum, edge_clauses, edges_of, extremal_word,
    negative_rectangle, representatives, source_rows)
from check_planar_counts_at_five_row_junctions import fixed_mass, source_tile
from check_sat_loss_at_five_row_junctions import print_native
from planar_counts_at_five_row_junctions import (
    band_source_bounds, midpoint_log2, native_weights, sign_characters, source_scopes)


def misses(row, bits):
    return not any(bits[abs(v)-1] ^ (v < 0) for v in row)


def literal_extrema():
    h = [[(-1)**((i & j).bit_count()) for j in range(16)] for i in range(16)]
    bent = [(-1)**bent_bit(i) for i in range(16)]
    for i, j in product(range(16), repeat=2):
        assert sum(a*b for a, b in zip(h[i], h[j])) == 16*(i == j)
    assert [sum(a*b for a, b in zip(row, bent)) for row in h] == [4*a for a in bent]
    native_total = scores = 0
    rng = Random(2304)
    for no in (False, True):
        clauses = tuple(edge_clauses(2, 0, 0, 1, no))
        assert len(source_scopes(clauses)) == PER_EDGE
        terms = sign_characters(source_scopes(clauses))
        assert [sum(abs(w) for scope, w in terms.items() if len(scope) == d) for d in range(4)] == [
            PER_EDGE, 0, 0, PER_EDGE]
        bits = extremal_word(2, 1, no)
        assert sum(misses(row, bits) for row in clauses) == no*192
        for test in range(33):
            word = bits if not test else tuple(rng.randrange(2) for _ in bits)
            spins = [(-1)**b for b in word]
            x = [spins[2*i]-spins[2*i+1] for i in range(16)]
            y = [spins[32+2*j]-spins[33+2*j] for j in range(16)]
            z = spins[64]-spins[65]
            cubic = z*sum(x[i]*y[j]*(h[i][j] if no else 1) for i, j in product(range(16), repeat=2))
            actual = sum(misses(row, word) for row in clauses)
            assert 8*actual == PER_EDGE+cubic and actual >= 192*no
            scores += len(clauses)
        # Fill the real path, auxiliaries, closing pad and optional NAE triangle of every clause.
        for decorated in (False, True):
            anchor, last, native = print_native(clauses, decorated)
            assignment = list(bits) + [0]*(last-len(bits))
            pos = anchor
            for clause, block in zip(clauses, native):
                chosen = next((i for i, v in enumerate(clause) if bits[abs(v)-1] ^ (v < 0)), -1)
                before = 0
                for i in range(3):
                    after = before ^ int(i == chosen)
                    assignment[pos:pos+3] = (after, 1, 1)
                    pos += 3
                    if decorated:
                        assignment[pos] = before ^ 1
                        pos += 1
                    before = after
                pos += 1
                assert sum(misses(row, assignment) for row in block) == (chosen < 0)
                native_total += len(block)
            assert pos == last and len(assignment) == last
    return scores, native_total


def graph_controls():
    n = 8
    graph = nx.complete_graph(n)
    graph.remove_edges_from((i, i+1) for i in range(0, n, 2))
    rng = Random(47)
    charges, costs = [], []
    for no in (False, True):
        rows = source_rows(graph, no)
        q, s = 38*n, PER_EDGE*3*n
        word = extremal_word(n, 3*n, no)
        minimum = sum(misses(row, word) for row in rows)
        assert minimum*32 == 3*s*no
        assert set(Counter(abs(v) for row in rows for v in row).values()) == {384, 1024}
        assert len(rows) == len(source_scopes(rows)) == s
        terms = sign_characters(source_scopes(rows))
        assert len(terms) == 1+s and terms[()] == s and all(len(group) in (0, 3) for group in terms)
        names = list(range(1, q+1))
        rng.shuffle(names)
        flip = [rng.choice((-1, 1)) for _ in names]
        switched = [tuple((1 if v > 0 else -1)*flip[abs(v)-1]*names[abs(v)-1] for v in row[::-1])
                    for row in rows]
        rng.shuffle(switched)
        assert negative_rectangle(rows) == negative_rectangle(switched) == no
        charges.append(minimum)
        costs.append([certified_log_from_minimum(s, q, minimum, d) for d in (False, True)])
    for yes, no in zip(*costs):
        assert 248*F(3, 32)-F(38, 6144) > F(2324, 100)
        assert yes[0]-no[1] > 23*s and max(yes[1]-yes[0], no[1]-no[0]) < s/90
    return n, q, s, charges, [interval[1]-interval[0] for interval in costs[0]]


def fair_source_controls():
    distribution = {32-2*j: F(comb(32, j), 1 << 32) for j in range(33)}
    strong = sum(p for s, p in distribution.items() if abs(s) >= 16)
    assert strong < F(1, 16) and sum(s*s*p for s, p in distribution.items()) == 32
    checks = 0
    for x, y, z in product(distribution, distribution, (-2, 0, 2)):
        energy8 = PER_EDGE+x*y*z
        assert energy8 >= PER_EDGE-x*x-y*y
        if abs(x) < 16 or abs(y) < 16:
            assert energy8 >= 8*128
        checks += 1
    return strong, checks


def cut_controls():
    rng = Random(2026)
    base = nx.complete_graph(8)
    base.remove_edges_from((i, i+1) for i in range(0, 8, 2))
    comparisons = cases = raw_kept = 0
    for graph in (base, nx.complete_bipartite_graph(6, 6), nx.random_regular_graph(6, 18, seed=18)):
        n = len(graph)
        edges = edges_of(graph)
        s = PER_EDGE*len(edges)
        affordable = 18*s//257
        cuts = [set(), set(range(affordable)),
                {PER_EDGE*e+c for e in range(len(edges)) for c in range(2)}]
        # A naive all-zero representative loses every edge on the third cut.
        cuts.extend(set(rng.sample(range(s), affordable)) for _ in range(6))
        for deleted in cuts:
            core, kept = representatives(edges, deleted)
            assert not deleted.intersection(kept.values())
            for e, index in kept.items():
                u, v = edges[e]
                assert index//PER_EDGE == e and (index % PER_EDGE)//2 == 32*core[u]+core[v]
            cases += 1
            raw_kept += len(kept)
        # For a fixed shore the worst deletion loses crossing edges first. This exact minimum
        # simultaneously checks every base-edge subset up to the full affordable bound.
        cap = 27*n//128
        shores = (combinations(range(n), k) for k in range((n+2)//3, 2*n//3+1))
        for group in shores:
            for vertices in group:
                shore = set(vertices)
                crossing = sum((u in shore) != (v in shore) for u, v in edges)
                assert 384*(crossing-cap) >= 47*n
                comparisons += 1
    return cases, raw_kept, comparisons


def near_planar_controls():
    # Attach K3,3 with a private third site per edge to a native grid tile. Its nine
    # ordinary clauses have a common completion at any prescribed value of their root.
    bridge, faces, guards, new = source_tile(1, 2, 3, False, 9)
    left, right = [1, new, new+1], [new+2, new+3, new+4]
    other_sites = left[1:]+right
    links = [(u, v, new+5+i) for i, (u, v) in enumerate(product(left, right))]
    cut_scope = tuple(sorted(links[0]))
    reports = []
    for no, decorated in product((False, True), repeat=2):
        bridge, faces, guards, _ = source_tile(1, 2, 3, no, 9)
        clauses = bridge+faces+[row for g in guards for row in g]+links
        s = len(clauses)
        assert s == 91 and 9*32 >= 3*s
        source = source_scopes(clauses)
        graph = nx.Graph(e for scope in source for e in combinations(scope, 2))
        assert not nx.check_planarity(graph)[0]
        h, den = native_weights(decorated)
        true = 0
        for u, v in product((0, 1), repeat=2):
            branch = fixed_mass(bridge, {1: u, 2: v}, h)[0]
            branch *= prod(fixed_mass(g, {1: u}, h)[0] for g in (faces, *guards))
            patch = 0
            for bits in product((0, 1), repeat=5):
                pin = {1: u} | dict(zip(other_sites, bits))
                patch += prod(h[pin[a]+pin[b]]+h[pin[a]+pin[b]+1] for a, b, _ in links)
            true += branch*patch
        native = F((1 << (s+1))*true, den**s)
        bounds, cut, peak = band_source_bounds(clauses, decorated, 26, precut=(cut_scope, cut_scope[::-1]))
        assert cut == 1 and bounds[0] <= native <= bounds[1] < bounds[0]*(1 << (18*s-1))
        normalized = midpoint_log2(tuple(w/((1 << (s+1))*(36 if decorated else 18)**s) for w in bounds))
        assert (normalized < -9*s) == no
        reports.append((int(no), int(decorated), cut, peak, normalized))
    singleton = [(1, -2, 3), (-1, 2, -3)]
    lower, cut, width = band_source_bounds(singleton, precut=((1, 2, 3),))
    h, den = native_weights(False)
    vals = [F(h[i]*h[3-i], den**2) for i in range(4)]
    assert lower == (64*min(vals), 64*max(vals)) and cut == 2 and width == 1
    return reports


if __name__ == "__main__":
    print("literal source scores and lifted printed rows", literal_extrema())
    print("expander vertices, junction bits, source clauses, exact minima and log widths", graph_controls())
    print("fair strong-site probability and edge-energy controls", fair_source_controls())
    print("original cuts, retained minor incidences, worst balanced shores", cut_controls())
    print("near-planar NO flag, decoration, precut clauses, width, normalized estimate", near_planar_controls())
