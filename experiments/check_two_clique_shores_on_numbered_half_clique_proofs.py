"""Replay the shared matching restriction with original-numbered upper and lower certificates."""

from collections import Counter
from itertools import combinations, permutations
from random import Random

from check_coloring_refutations_on_original_half_clique_clauses import bits, check_plan, native_case
from coloring_certificates_on_numbered_half_clique_clauses import (
    adjacency_lists, complementary_pairs, numbered_two_clique_word, visible_plan,
)
from width_three_consequences_of_numbered_clique_panels import public_host


def projected_edges(side, missing, order):
    assert sorted(order) == list(range(2*side+2))
    return {tuple(sorted((order[a], order[b]))) for a, b in combinations(range(2*side), 2)
            if (a, b) not in missing}


def permission_words(side, missing, order, expected_cliques=None):
    n = 2*side+2
    host = public_host(n)
    holes = sorted(missing) if expected_cliques is None else list(expected_cliques)
    sizes = []
    for edge in [None, *holes]:
        removed = missing if edge is None else missing - {edge}
        edges = projected_edges(side, removed, order)
        graph = bits(edges, n)
        printed = [*host.clauses, *host.printed_permissions(graph)]
        Random(90115+n).shuffle(printed)
        output = numbered_two_clique_word(printed)
        cliques = [q for q in combinations(range(n), n//2) if all(e in edges for e in combinations(q, 2))]
        assert bool(output) == bool(cliques)
        if edge is not None and expected_cliques is not None:
            assert cliques == expected_cliques[edge]
        if output is not None:
            chosen, values = output
            assert chosen in cliques and all(any(values[abs(lit)] == (lit > 0) for lit in row)
                                              for row in printed)
        sizes.append(len(cliques))
    return sizes


def graph_projections():
    rng = Random(14473)
    counts = Counter()
    for side, masks in ((3, range(512)), (4, [rng.getrandbits(16) for _ in range(256)])):
        assignments = tuple(permutations(range(side)))
        n = 2*side+2
        for mask in masks:
            missing = {(a, side+b) for a in range(side) for b in range(side)
                       if mask >> (a*side+b) & 1}
            order = list(range(n))
            rng.shuffle(order)
            edges = projected_edges(side, missing, order)
            graph = bits(edges, n)
            plan = visible_plan(graph, n)
            perfect = any(all((a, side+b) in missing for a,b in enumerate(p)) for p in assignments)
            assert len(plan) == int(perfect)
            if plan:
                check_plan(plan, edges, n)
            core = set(order[:2*side])
            adjacency = adjacency_lists(graph, n)
            complement = {v: core - adjacency[v] - {v} for v in core}
            colors, clique = complementary_pairs(complement, core)
            assert len(clique) == len(set(colors.values()))
            assert (len(clique) == side) == perfect
            assert all(e in edges for e in combinations(clique, 2))
            counts[side, perfect] += 1
    return dict(counts)


if __name__ == "__main__":
    print("Blind co-bipartite projection controls", graph_projections(), flush=True)
    path = [0, 3, 1, 4, 2, 5]
    path_edges = [tuple(sorted(e)) for e in zip(path, path[1:])]
    expected = dict(zip(path_edges, [[(0, 3, 4, 5)], [], [(0, 1, 4, 5)], [], [(0, 1, 2, 5)]]))
    data = projected_edges(3, set(path_edges), tuple(range(8)))
    print("Six-site missing path, direct native proof", native_case(8, data, 1), flush=True)
    print("Original and five path-edge edits, native words", permission_words(
        3, set(path_edges), tuple(range(8)), expected), flush=True)
    missing = {(0, 4), (0, 7), (1, 4), (1, 5), (1, 7), (2, 4), (2, 6), (2, 7), (3, 7)}
    order = (2, 1, 5, 8, 6, 9, 0, 4, 3, 7)
    data = projected_edges(4, missing, order)
    print("Ten-site input missed by the previous one-split selector", native_case(10, data, 1), flush=True)
    print("Nine edge edits, native words", permission_words(4, missing, order), flush=True)
