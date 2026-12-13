"""Enumerate successful, impossible and empty measured sectors and every deleted prefix."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import prod
from operator import xor
from random import Random

import networkx as nx

from check_nonplanar_matching_signs_at_measured_prism_names import TEN
from learning_nonplanar_pfaffian_signs_only_on_the_measured_prism_sector import (
    Labels, MeasuredCounts, binary_moments, corrected_graph, edge,
)
from learning_pfaffian_signs_on_actual_matchings import (
    crossings, evaluate, perfect_matchings, solve,
)


def partial_words(edges, start=0, prefix=(), used=frozenset()):
    yield prefix
    for j, e in enumerate(edges[start:], start):
        if not used.intersection(e):
            yield from partial_words(edges, j+1, prefix+(e,), used.union(e))


def test_sector(graph, checks, target, expected, stats, rng):
    n, rank = len(graph), len(checks)
    edges = sorted(edge(*pair) for pair in graph.edges)
    labels = {e: sum(((mask >> i) & 1) << j for j, mask in enumerate(checks))
              for i, e in enumerate(edges)}
    matches = [m for m in perfect_matchings(n, edges)
               if all((mask & m).bit_count() % 2 == (target >> j & 1)
                      for j, mask in enumerate(checks))]
    q = crossings(edges)
    legal = solve(1+len(edges), [(1 | (m << 1), evaluate(q, m)) for m in matches])
    assert (legal is not None) == expected
    stats["sectors"] += 1
    # Compare binary crossing/edge moments to the defining polynomials.
    ring = Labels(n, rank)
    pairs = [((v & -v).bit_length()-1, v.bit_length()-1) for v in q]
    for i in range(10):
        w = [rng.randrange(ring.size) if i else 0 for _ in edges]
        moments = binary_moments(ring, n, edges, list(labels.values()), w, pairs, target)
        if moments is None:
            stats["erased"] += 1
            assert not reduce(xor, (reduce(ring.mul, (a for j, a in enumerate(w) if m >> j & 1), 1)
                                    for m in perfect_matchings(n, edges)), 0)
            continue
        truth = [0]*(len(edges)+2)
        for m in matches:
            weight = reduce(ring.mul, (a for j, a in enumerate(w) if m >> j & 1), 1)
            truth[0] ^= weight
            for j in range(len(edges)):
                if m >> j & 1:
                    truth[j+1] ^= weight
            if evaluate(q, m):
                truth[-1] ^= weight
        assert moments == truth
        stats["moments"] += len(moments)
    try:
        fit, plain = corrected_graph(graph, labels, target, rank, Fraction(1, 2**48), rng)
    except ValueError as error:
        assert not expected and "no affine" in str(error)
        stats["refusals"] += 1
        return
    assert expected and all(((1 | (m << 1)) & fit).bit_count() % 2 == evaluate(q, m) for m in matches)
    assert plain.total == len(matches)
    if not matches:
        stats["empty"] += 1
    for k in range(3):
        weights = {e: 1 if not k else (j+1) % 3 + (k == 1) for j, e in enumerate(edges)}
        model = MeasuredCounts(graph, labels, target, rank, fit, weights)
        ways = {m: prod(weights[e] for j, e in enumerate(edges) if m >> j & 1) for m in matches}
        assert sum(ways.values()) == model.total
        for prefix in partial_words(edges):
            bits = sum(1 << edges.index(e) for e in prefix)
            count = sum(w for m, w in ways.items() if bits & m == bits)
            assert model.count(prefix) == count
            first = [i for e in prefix for i in e]
            permutation = first + sorted(set(graph)-set(first))
            if count and sum(u > v for u, v in combinations(permutation, 2)) % 2:
                stats["odd positive"] += 1
            stats["prefixes"] += 1
            stats["zero"] += int(count == 0)
        seen = Counter()
        for j in range(model.total):
            mate = model.unrank(j)
            seen[sum(1 << i for i, (u, v) in enumerate(edges) if mate[u] == v)] += 1
        assert seen == Counter(ways)
        stats["unranked"] += model.total


def check():
    stats = Counter()
    rng = Random(416017)
    k = nx.complete_bipartite_graph(3, 3)
    g = nx.Graph(TEN)
    both = nx.disjoint_union(k, k)
    assert nx.edge_connectivity(g) == 3 and not nx.check_planarity(g)[0]
    matches = perfect_matchings(10, TEN)
    odd = [m for m in matches if (m & 289).bit_count() % 2]
    assert len(matches) == 13 and len(odd) == 5
    assert all(any(m >> i & 1 for m in odd) for i in range(15))
    assert all((21 & ((m << 1) | 1)).bit_count() % 2 == evaluate(crossings(TEN), m) for m in odd)
    six = (6689, 9537, 20618, 9738, 16692, 2260)
    assert set(six) <= set(matches).difference(odd) and not reduce(xor, six)
    assert sum(evaluate(crossings(TEN), m) for m in six) % 2
    for graph, forms, answers in [
        (nx.Graph(), [], (True,)), (nx.complete_graph(4), [0], (True, True)),
        (k, [], (False,)), (k, [273], (True, True)), (g, [], (False,)),
        (g, [289], (False, True)), (both, [273 | (273 << 9)], (False, False)),
        (both, [273, 273 << 9], (True,)*4),
    ]:
        for target, ok in enumerate(answers):
            test_sector(graph, forms, target, ok, stats, rng)
    assert stats["odd positive"] and stats["erased"] and stats["empty"]
    print("sector and prefix census", dict(stats))


if __name__ == "__main__":
    check()
