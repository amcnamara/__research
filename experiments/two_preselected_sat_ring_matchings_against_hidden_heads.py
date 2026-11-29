"""Construct hidden SAT head signs against pairs of geometry-only local matching choices."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

import networkx as nx

from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import RingEncoding, literal_row
from independent_separating_parities_for_two_scope_sat import read_scopes, residual_cycles
from joint_projection_clause_forest import binary_word
from reading_variable_consistency_rings_from_signed_sat_clauses import minority_pin, read_ring


def partition_parent(side, choices):
    if side < 2 or len(choices) != side**2:
        raise ValueError("supply one target state per block of a nontrivial square torus")
    rows = []
    def name(i, j, group, position):
        return 1+9*((i % side)*side+j % side)+3*group+position
    for i, j in product(range(side), repeat=2):
        nominee, value = choices[i*side+j]
        heads = []
        for g in range(3):
            scope = tuple(name(i, j, g, pos) for pos in range(3))
            rows.extend(literal_row(scope, h) for h in range(8) if (h & 1) != value)
            heads.append(scope[0] if (g == nominee) == bool(value) else -scope[0])
        rows.append(tuple(heads))
        for pos in (1, 2):
            rows.append((name(i, j, 0, pos), name(i+1, j, 1, pos), name(i, j+1, 2, pos)))
    return rows


def missing_signals(block, pair):
    # Each block prints four face rows per head, then its target at local index 12.
    missing = set()
    j = 15*block+12
    for k, val in product(range(3), range(2)):
        v = RingEncoding.sites(3*j+k)[val]
        if all(v not in matching for matching in pair):
            missing.add((k, val))
    return missing


def sign_against_pairs(blocks, menu):
    states = list(product(range(3), range(2)))
    tables = [[missing_signals(g, pair) for g in range(blocks)] for pair in menu]
    if any(len(missed) < 2 for row in tables for missed in row):
        raise ValueError("a supplied pair is incompatible with the target NAE")
    ratio = Fraction(3, 4)
    factors = [[1-(1-ratio)*len(missed)/6 for missed in row] for row in tables]
    weights = [prod(row) for row in factors]
    initial = sum(weights)
    selected = []
    for g in range(blocks):
        partial = [w/fs[g] for w, fs in zip(weights, factors, strict=True)]
        candidates = []
        for state in states:
            updated = [w*ratio if state in row[g] else w for w, row in zip(partial, tables, strict=True)]
            candidates.append((sum(updated), state, updated))
        _, choice, weights = min(candidates)
        selected.append(choice)
    conflicts = [sum(state in miss for state, miss in zip(selected, row, strict=True)) for row in tables]
    assert sum(ratio**n for n in conflicts) <= initial
    return selected, conflicts, initial


def three_fixed_matchings(counts):
    totals, _, incident = read_scopes(counts)
    graph = nx.Graph()
    for v, scopes in incident.items():
        a, b = scopes
        graph.add_edge(a, b, site=v)
    lows = {s for s in totals if totals[s] == 2}
    paired = nx.algorithms.bipartite.maximum_matching(graph, top_nodes=lows)
    first = {graph[s][paired[s]]["site"] for s in lows}
    others = (set(), set())
    for cycle in residual_cycles(incident, first):
        for j, (v, _, _) in enumerate(cycle):
            others[j % 2].add(v)
    return (first, *others)


def shortened_parent(layer, pair):
    short = []
    units = set()
    offered = pair[0] | pair[1]
    for row in layer.clauses:
        kept = []
        for a in row:
            if (a.y if a.literal > 0 else a.x) in offered:
                kept.append(a.literal)
            if a.z not in offered and not {a.x, a.y} <= offered:
                units.add(abs(a.literal) if a.y in offered else -abs(a.literal))
        short.append(tuple(kept))
    return short, units


def labels_from_short_word(layer, counts, pair, word):
    short, units = shortened_parent(layer, pair)
    if any(not (word[abs(v)] ^ (v < 0)) for v in units):
        raise ValueError("a repeated signal edge imposes a violated original unit")
    full = {}
    gaps = []
    for clause, kept, (filler, holes) in zip(layer.clauses, short, layer.fillers, strict=True):
        nominee = next((a for a in clause if a.literal in kept and word[abs(a.literal)] ^ (a.literal < 0)), None)
        if nominee is None:
            gaps.append(clause[0].z)
        for a in clause:
            b = word[abs(a.literal)]
            full[a.x], full[a.y] = b ^ a.flips[0], b ^ a.flips[1]
            full[a.z] = int(a == nominee) ^ a.flips[2]
        for k, v in enumerate(filler):
            full[v] = minority_pin(holes, k)
    totals, excluded, ends = read_scopes(counts)
    labels = {s: sum(full[v] << k for k, v in enumerate(s)) for s in totals}
    for z in gaps:
        low, = (s for s in ends[z] if totals[s] == 2)
        labels[low] ^= 1 << low.index(z)
    switches = set()
    for s in totals:
        if totals[s] == 3:
            v, = pair[0].intersection(s)
            if full[v] != minority_pin(excluded[s], s.index(v)):
                switches.add(s)
    return labels, switches, len(gaps)


def acquire_binary_pair(counts):
    layer = read_ring(counts)
    sites = max(abs(v) for row in layer.old for v in row)
    for pair in combinations(three_fixed_matchings(counts), 2):
        short, units = shortened_parent(layer, pair)
        if all(len(row) <= 2 for row in short):
            bits = binary_word(sites, short+[(v,) for v in units])
            if bits is not None:
                labels, switches, gaps = labels_from_short_word(layer, counts, pair, dict(enumerate(bits, 1)))
                if gaps:
                    raise ArithmeticError("the binary assignment missed a surviving clause")
                return pair, labels, switches
    raise ValueError("none of the three named pairs exposes a satisfiable binary presentation")
