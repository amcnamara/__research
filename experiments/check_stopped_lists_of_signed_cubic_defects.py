"""Check an independently generated stopped reference against full signed edge-word laws."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil

from unique_defect_search_on_signed_cubic_graphs import components, incident_rows


def expansion(n, edges):
    return min(F(sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges), mask.bit_count())
               for mask in range(1, 1 << n) if mask.bit_count() * 2 <= n)


def atoms(n, edges):
    rows = incident_rows(n, edges)
    words = []
    for word in range(1 << len(edges)):
        failed = [v for v, row in enumerate(rows)
                  if (sum(word >> e & 1 for e in row) % 2) != int(v == 0)]
        if len(failed) == 1:
            words.append((word, failed[0]))
    return words


def policy(seed, mask, values, nbits):
    remaining = [j for j in range(nbits) if not mask >> j & 1]
    code = (seed + 5) * (mask + 11) + (values + 1) * (seed + 37)
    if not remaining or code % 11 < mask.bit_count() or (not mask and seed == 0):
        return None
    return remaining[code % len(remaining)]


def stopped_test(n, edges, words, weights, h, seed, stats):
    prior = tuple(F(w, sum(weights)) for w in weights)
    beta = max(prior)
    cap = ceil(h / (2 * beta)) - 1
    full_edges = (1 << len(edges)) - 1
    fibers = Counter(v for _, v in words)
    real, blind = Counter(), Counter()
    real_cost, long_prob = F(0), F(0)
    for word, vertex in words:
        probability = prior[vertex] / fibers[vertex]
        mask = values = 0
        while (edge := policy(seed, mask, values, len(edges))) is not None:
            mask |= 1 << edge
            values |= word & (1 << edge)
        real[vertex, (mask, values, False)] += probability
        real_cost += probability * mask.bit_count()
        long_prob += probability * (mask.bit_count() > cap)

    ref_cost = lost = F(0)
    rows = incident_rows(n, edges)

    def visit(mask, values, probability):
        nonlocal ref_cost, lost
        parts = components(tuple(range(n)), edges, full_edges ^ mask)
        giant = max(parts, key=len)
        assert len(giant) * 2 > n
        actual = Counter(v for w, v in words if w & mask == values)
        for v in range(n):
            assert F(actual[v], fibers[v]) == (probability if v in giant else 0)
            stats["exact vertex likelihoods along the stopped blind path"] += 1
        edge = policy(seed, mask, values, len(edges))
        if edge is None or mask.bit_count() == cap:
            out = mask, values, edge is not None
            for v in range(n):
                blind[v, out] += probability * prior[v]
            outside = sum(prior[v] for v in range(n) if v not in giant)
            assert outside <= beta * mask.bit_count() / h
            lost += probability * outside
            ref_cost += probability * mask.bit_count()
            return
        next_mask = mask | (1 << edge)
        parts = components(tuple(range(n)), edges, full_edges ^ next_mask)
        largest = max(parts, key=len)
        branches = []
        for b in (0, 1):
            following = values | (b << edge)
            charges = [(sum((following >> e) & 1 for e in row) + int(v == 0)) % 2
                       for v, row in enumerate(rows)]
            if all(sum(charges[v] for v in group) % 2 == (group == largest) for group in parts):
                branches.append(following)
        assert branches
        for following in branches:
            visit(next_mask, following, probability / len(branches))

    visit(0, 0, F(1))
    assert sum(real.values()) == sum(blind.values()) == 1
    distance = sum(abs(real[k] - blind[k]) for k in set(real) | set(blind)) / 2
    assert ref_cost <= 2 * real_cost
    assert distance <= lost + long_prob <= 4 * beta * real_cost / h
    stats["joint true transcripts versus a defect-independent record"] += 1


def payoffs(n, edges, words, weights, width, cost, stats):
    """Optimize actual success minus linear expected cost in two different models."""
    def stop(vertices):
        return sum(sorted((weights[v] for v in vertices), reverse=True)[:width])

    @lru_cache(None)
    def by_graph(vertices, free):
        best = stop(vertices)
        for j in range(len(edges)):
            if not free >> j & 1:
                continue
            after = free ^ (1 << j)
            parts = components(vertices, edges, after)
            score = -cost * sum(weights[v] for v in vertices)
            for part in parts:
                sub = sum(1 << i for i, (a, b) in enumerate(edges)
                          if after >> i & 1 and a in part and b in part)
                score += by_graph(part, sub)
            best = max(best, score)
        return best

    @lru_cache(None)
    def by_words(mask, values):
        filtered = [(w, v) for w, v in words if w & mask == values]
        weighted = Counter()
        for _, v in filtered:
            weighted[v] += weights[v]
        best = sum(sorted(weighted.values(), reverse=True)[:width])
        for j in range(len(edges)):
            bit = 1 << j
            if not mask & bit:
                lo = by_words(mask | bit, values)
                hi = by_words(mask | bit, values | bit)
                best = max(best, lo + hi - cost * sum(weighted.values()))
        return best

    scale = len(words) // n
    best = by_graph(tuple(range(n)), (1 << len(edges)) - 1)
    assert by_words(0, 0) == scale * best
    stats["weighted-list optima from both adaptive stopping recurrences"] += 1
    return best


def main():
    stats = Counter()
    graphs = [tuple(combinations(range(4), 2)),
              tuple((i, j) for i in range(3) for j in range(3, 6)),
              ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5))]
    for edges in graphs:
        n = 1 + max(max(e) for e in edges)
        words = atoms(n, edges)
        h = expansion(n, edges)
        for weights in ((1,) * n, tuple(range(n)), (0,) + (1,) * (n - 1), (2, 1) * (n // 2)):
            for seed in range(16):
                stopped_test(n, edges, words, weights, h, seed, stats)
            if n == 4:
                for width, cost in product((1, 2, 3), (F(0), F(1, 10), F(1, 5),
                                                       4 * F(max(weights), sum(weights)) / h)):
                    best = payoffs(n, edges, words, weights, width, cost, stats)
                    if cost == 4 * F(max(weights), sum(weights)) / h:
                        assert best == sum(sorted(weights, reverse=True)[:width])
        if n == 4:
            for width, exact_cost in ((1, F(3, 20)), (2, F(1, 8)), (3, F(1, 12))):
                assert payoffs(n, edges, words, (1,) * n, width, exact_cost, stats) == width
                print(f"K4 uniform unique defect, list {width}: optimal gain per mean read {exact_cost}")
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
