"""Verify the color prices, graph coloring and complete named returns."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from check_all_nae_ties_on_a_simple_five_use_sat_ring import parallel_majority_repair
from check_best_nae_optima_on_satisfiable_five_use_sat import majority_word, source
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from mixed_nae_rounding_at_the_original_clause_cutoff import gram_inequalities
from passing_five_use_sat_from_imperfect_signed_literal_colors import (
    COLORS, CUTS, arc_bit, colored_word, price, ten_colors,
)
from rounding_signed_rainbow_sat_without_the_coloring import passing_word


GOOD = ((-1, -4, -5), (2, -3, -6), (-1, 2, 3), (-4, -5, 6), (1, 3, 4),
        (-2, 5, 6), (-1, -2, 5), (-3, -4, -6), (1, -3, -5), (2, 4, -6))
GOOD_COLORS = ((2, 0), (2, 1), (1, 0), (0, 2), (2, 1), (0, 1))
CHANGED_COLORS = ((0, 1), (0, 1), (2, 1), (1, 0), (0, 2), (1, 2))


def price_types():
    amounts = defaultdict(set)
    arcs = tuple(permutations(range(3), 2))
    for triple in product(arcs, repeat=3):
        failures = sum(not any(arc_bit(arc, winner, i in cut) for i, arc in enumerate(triple))
                       for winner in COLORS for cut in CUTS)
        key = len({a for a, _ in triple}), len(set(triple))
        amounts[key].add(Fraction(failures, 3*len(CUTS)))
    assert amounts[3, 3] == {0}
    assert amounts[1, 1] == {Fraction(13, 36)}
    assert amounts[1, 2] == {Fraction(13, 54)}
    assert max(amounts[2, 2] | amounts[2, 3]) == Fraction(1, 3)
    print("all 216 arc triples over 756 choices", dict(sorted(amounts.items())), flush=True)


def graph_controls():
    # Triples {v, v+i, v+j} in five parallel layers on F_3^3. The ten neighbor
    # differences are distinct, yielding a genuine ten-regular, noncomplete primal.
    coordinates = list(product(range(3), repeat=3))
    directions = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1))
    graph = nx.Graph()
    for direction in directions:
        lines = {frozenset(tuple((a+c*b) % 3 for a, b in zip(v, direction))
                           for c in range(3)) for v in coordinates}
        for line in lines:
            graph.add_edges_from(combinations(line, 2))
    assert {d for _, d in graph.degree()} == {10}
    colors = ten_colors(graph)
    assert set(colors.values()) <= set(range(10))
    assert all(colors[u] != colors[v] for u, v in graph.edges)
    # A ten-regular graph with a cut vertex checks the other regular branch.
    articulated = nx.Graph()
    for j in range(5):
        names = list(range(11*j+1, 11*j+12))
        articulated.add_edges_from(combinations(names, 2))
        articulated.remove_edge(*names[:2])
        articulated.add_edges_from((0, v) for v in names[:2])
    assert {d for _, d in articulated.degree()} == {10}
    colors = ten_colors(articulated)
    assert all(colors[u] != colors[v] for u, v in articulated.edges)


def module(hostile):
    if not hostile:
        return GOOD, GOOD_COLORS, (1, 0)
    colors = []
    for i in range(3):
        tail = ((i+1) % 3, (i+2) % 3)
        if i:
            tail = tail[::-1]
        colors.extend((((i+1) % 3, i), tail, tail))
    return source(1), colors, (13, 0)


def connected_fixture(k):
    rows, ports, arcs = [], [], {}
    for hostile in [True]*(31*k) + [False]*(61*k):
        local, table, (row, slot) = module(hostile)
        port = local[row][slot]
        assert port > 0
        a, b = table[port-1]
        change = {a: 0, b: 1, next(iter(COLORS - {a, b})): 2}
        offset = len(arcs)
        ports.append((len(rows)+row, slot))
        rows.extend([((1 if x > 0 else -1)*(offset+abs(x))) for x in triple] for triple in local)
        for i, (a, b) in enumerate(table, offset+1):
            arcs[i] = change[a], change[b]
    names = [rows[row][slot] for row, slot in ports]
    for j, (row, slot) in enumerate(ports):
        rows[row][slot] = names[(j+1) % len(names)]
    return rows, arcs


def scramble(rows, arcs, seed):
    rng = Random(seed)
    labels = list(arcs)
    rng.shuffle(labels)
    mapping = {v: u*rng.choice((-1, 1)) for v, u in zip(arcs, labels)}
    moved = {abs(mapping[v]): pair if mapping[v] > 0 else pair[::-1] for v, pair in arcs.items()}
    emitted = []
    for row in rows:
        new = [(1 if x > 0 else -1)*mapping[abs(x)] for x in row]
        rng.shuffle(new)
        emitted.append(tuple(new))
    rng.shuffle(emitted)
    return emitted, moved


def rainbow_errors(rows, arcs):
    return sum(len({arcs[abs(x)][x < 0] for x in row}) < 3 for row in rows)


def gram_conflict(rows):
    # Use the incumbent's actual named inequalities. Four left sides sum to zero,
    # whereas the four bounds sum to -4, before any positive-semidefinite test.
    _, inequalities = gram_inequalities(rows)
    groups = defaultdict(list)
    for terms, bound in inequalities:
        assert bound == -1
        groups[tuple((i, j) for i, j, _ in terms)].append(tuple(c for _, _, c in terms))
    return sum(len(group) == 4 and all(sum(col) == 0 for col in zip(*group))
               for group in groups.values())


def scores(rows, words):
    for name, word in words.items():
        value = price(rows, word)
        results = [complete_native(rows, word, d) for d in (False, True)]
        assert all(r[2] == value for r in results)
        print(name, "source", len(rows), "loss", value, "prints", results, flush=True)


def same_input(k):
    rows, arcs = scramble(*connected_fixture(k), 525170 + k)
    degree = Counter(abs(x) for row in rows for x in row)
    assert set(degree.values()) == {5}
    bad = rainbow_errors(rows, arcs)
    assert (len(rows), bad) == (1075*k, 186*k)
    assert Fraction(11, 64) < Fraction(bad, len(rows)) < Fraction(9, 52)
    assert gram_conflict(rows) == 93*k
    word, value = colored_word(rows, arcs)
    assert 36*value <= 13*bad and 16*value < len(rows)
    raw = majority_word(rows)
    majority = {v: (raw >> (v-1)) & 1 for v in degree}
    assert price(rows, majority) == 122*k
    repaired = parallel_majority_repair(rows)
    print("actual table errors", bad, "four-inequality obstructions", 93*k, flush=True)
    scores(rows, {"supplied palette": word, "signed majority": majority,
                  "parallel majority repair": {v: (repaired >> (v-1)) & 1 for v in degree}})


def feasible_comparison():
    # Same received rows for the actual table-free numerical entry and the supplied
    # color entry. One of two disjoint six-site tables has two defects.
    rows = GOOD + tuple(tuple((1 if v > 0 else -1)*(6+abs(v)) for v in row) for row in GOOD)
    arcs = dict(enumerate(GOOD_COLORS + CHANGED_COLORS, 1))
    assert rainbow_errors(rows, arcs) == 2
    hidden = passing_word(rows, coins=Random(1))
    assert hidden is not None and price(rows, hidden) == 0
    supplied, value = colored_word(rows, arcs)
    assert value == 0
    scores(rows, {"actual table-free Gram": hidden, "supplied palette": supplied})


if __name__ == "__main__":
    price_types()
    graph_controls()
    feasible_comparison()
    for size in (1, 8):
        same_input(size)
