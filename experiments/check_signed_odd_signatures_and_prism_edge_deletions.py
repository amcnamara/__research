"""Literal substitutions on every signed small table, plus arbitrary disabled input edges."""

from collections import Counter
from functools import reduce
from itertools import combinations, product
from math import prod
from operator import xor
from random import Random

import networkx as nx

from check_three_edge_contraction_on_the_numbered_prism_words import EDGES
from learning_pfaffian_signs_on_actual_matchings import perfect_matchings
from recovering_many_planar_matching_attachments_from_prism_parity_rows import keys
from recovering_three_edge_matching_attachments_on_numbered_prism_shores import (
    ODD, ThreeStar, substitute, three_shores,
)


def local():
    profiles = Counter()
    for values in product(range(-2, 3), repeat=4):
        table = dict(zip(ODD, values, strict=True))
        g, weights = nx.Graph(), {}
        scale, profile = substitute(g, weights, (0, 1, 2), 3, table)
        profiles[profile] += 1
        if not scale:
            assert not any(values)
            continue
        assert scale > 0 and nx.check_planarity(g)[0]
        for mask in range(8):
            nodes = sorted(v for v in g if v >= 3 or mask >> v & 1)
            kept = [e for e in keys(g) if all(v in nodes for v in e)]
            relabel = [(nodes.index(v), nodes.index(w)) for v, w in kept]
            terms = perfect_matchings(len(nodes), relabel)
            total = sum(prod(weights[e] for j, e in enumerate(kept) if m >> j & 1) for m in terms)
            assert total == scale*table.get(mask, 0)
    assert set(profiles) == {None, 0, 3, 5, 6}
    print("all signed triangle profiles", dict(profiles))


def cuts(g):
    brute = {}
    for triple in combinations(keys(g), 3):
        if len(set().union(*triple)) < 6:
            continue
        rest = g.copy()
        rest.remove_edges_from(triple)
        if not nx.is_connected(rest):
            for side in nx.connected_components(rest):
                brute[frozenset(side)] = triple
    assert brute == dict(three_shores(g))
    return len(brute)


def stress():
    stats = Counter()
    for g in (nx.complete_graph(4), nx.circular_ladder_graph(3), nx.cubical_graph(),
              nx.dodecahedral_graph(), nx.Graph(EDGES)):
        stats["proper shores"] += cuts(g)
    rng = Random(65150)
    source = nx.Graph(EDGES)
    for k in range(12):
        perm = dict(enumerate(rng.sample(list(source), len(source))))
        g = nx.relabel_nodes(source, perm)
        edges = keys(g)
        outputs = perfect_matchings(len(g), edges)
        assert len(outputs) == 6
        labels = {e: rng.randrange(8) for e in edges}
        buckets = {i: set() for i in range(8)}
        for m in outputs:
            tag = reduce(xor, (labels[e] for i, e in enumerate(edges) if m >> i & 1), 0)
            buckets[tag].add(m)
        for target, valid in buckets.items():
            model = ThreeStar(g, labels, target, 3, 3)
            assert model.order == 3 and len(model.leaves) == 2
            assert model.count == len(valid)
            stats["targets"] += 1
            stats["empty"] += int(not valid)
            words = set()
            for j in range(model.count):
                mate = model.unrank(j)
                words.add(sum(1 << i for i, (v, w) in enumerate(edges) if mate[v] == w))
            assert words == valid
            stats["words"] += len(words)
            for index, e in enumerate(edges):
                assert model.restricted({e}) == sum(not (m >> index & 1) for m in valid)
                stats["independent erasures"] += 1
            for _ in range(4):
                absent = set(rng.sample(edges, rng.randrange(2, 7)))
                bits = sum(1 << i for i, e in enumerate(edges) if e in absent)
                assert model.restricted(absent) == sum(not (m & bits) for m in valid)
                stats["mixed deletions"] += 1
            stats["multiple orientations"] += int(len(model.orientations) >= 2)
    assert stats["empty"] and stats["multiple orientations"]
    print("proper bonds and signed conditionals", dict(stats))


if __name__ == "__main__":
    local()
    stress()
