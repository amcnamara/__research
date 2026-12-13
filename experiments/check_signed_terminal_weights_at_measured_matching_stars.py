"""Signed character weights and every terminal branch on a permuted family of K4 splices."""

from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor
from random import Random

import networkx as nx

from learning_pfaffian_signs_on_actual_matchings import perfect_matchings
from recovering_many_planar_matching_attachments_from_prism_parity_rows import Star, edge, keys


def splices():
    graph = nx.complete_graph(4)
    hinges = []
    for v, w in combinations((1, 2, 3), 2):
        k = len(graph)
        graph.remove_edge(v, w)
        graph.add_edges_from((i+k, j+k) for i, j in nx.complete_graph(4).edges if (i, j) != (0, 1))
        graph.add_edges_from([(v, k), (w, k+1)])
        hinges.append((v, k))
    return graph, hinges


def check():
    graph, hinges = splices()
    rng = Random(14)
    stats = Counter()
    for trial in range(8):
        order = rng.sample(list(graph), len(graph))
        new = nx.relabel_nodes(graph, dict(enumerate(order)))
        edges = keys(new)
        outputs = perfect_matchings(len(new), edges)
        assert len(outputs) == 12
        rank = 3 if not trial else 4
        if not trial:
            labels = dict.fromkeys(edges, 0)
            for i, (v, w) in enumerate(hinges):
                labels[edge(order[v], order[w])] = 1 << i
        else:
            labels = {e: rng.randrange(1 << rank) for e in edges}
        buckets = {i: set() for i in range(1 << rank)}
        for mask in outputs:
            tag = reduce(xor, (labels[e] for i, e in enumerate(edges) if mask >> i & 1), 0)
            buckets[tag].add(mask)
        for tag, choices in buckets.items():
            model = Star(new, labels, tag, rank, rank)
            assert model.count == len(choices)
            assert len(model.leaves) == 3 if trial == 0 else len(model.leaves) in (1, 3)
            stats["targets"] += 1
            stats["empty"] += int(not choices)
            for leaf in model.leaves:
                a, b = leaf.transforms(set())[0]
                stats["forbidden zero"] += int(a == 0 < b)
                stats["forbidden one"] += int(b == 0 < a)
            actual = set()
            for j in range(model.count):
                mate = model.unrank(j)
                actual.add(sum(1 << i for i, (v, w) in enumerate(edges) if mate[v] == w))
            assert actual == choices
            stats["words"] += model.count
            for i, e in enumerate(edges):
                assert model.restricted({e}) == sum(not (mask >> i & 1) for mask in choices)
                stats["independent erasures"] += 1
            for _ in range(3):
                absent = set(rng.sample(edges, rng.randrange(1, 8)))
                bits = sum(1 << j for j, e in enumerate(edges) if e in absent)
                assert model.restricted(absent) == sum(not (mask & bits) for mask in choices)
                stats["mixed deletions"] += 1
    assert stats["forbidden zero"] and stats["forbidden one"]
    print("direct star controls", dict(stats))


if __name__ == "__main__":
    check()
