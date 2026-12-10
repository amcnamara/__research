"""Read cover weights and counts from physical prism edges, independently of the measured-state solver."""

from collections import Counter
from itertools import combinations, product
from math import prod

import networkx as nx

from measuring_supported_affine_codes_on_planar_sat_ornaments import compile_matching
from planar_independent_sets_in_named_buffered_sat_reference_words import triangle_rich_cubic


def cover(word, triples, size):
    occupied = Counter(v for i, triple in enumerate(triples) if word >> i & 1 for v in triple)
    return len(occupied) == 3 * size and all(count == 1 for count in occupied.values())


def feature_word(word, job):
    """Extend freely selected triples by the forced singleton and successive XOR coordinates."""
    values = [(word >> j) & 1 for j in range(len(job.triples))]
    carries = []
    for v in range(3 * job.size):
        bits = [values[j] for j, triple in enumerate(job.triples) if v in triple]
        singleton = 1 ^ (sum(bits) % 2)
        values.append(singleton)
        bits.append(singleton)
        while len(bits) > 3:
            left = bits.pop(0) ^ bits.pop(0)
            carries.append(left)
            bits.insert(0, left)
    result = tuple(values + carries)
    assert len(result) == len(job.features) and job.valid(result)
    return result


def enumerate_edge(graph):
    """Count minima and keep one attaining interior from the actual old–interior adjacencies."""
    rich, _ = triangle_rich_cubic(graph)
    n = len(graph)
    first, second = next(iter(graph.edges))
    interior = list(range(n, n + 12))
    induced = [(a - n, b - n) for a, b in rich.edges if a in interior and b in interior]
    boundaries = [[b - n for b in rich[v] if b in interior] for v in (first, second)]
    assert boundaries == [[0], [1]]
    tables = {}
    for endpoints in product((0, 1), repeat=2):
        for x in range(1 << 12):
            conflict = sum((x >> a) & (x >> b) & 1 for a, b in induced)
            conflict += sum(value * ((x >> sites[0]) & 1)
                            for value, sites in zip(endpoints, boundaries, strict=True))
            energy = 2 * conflict - x.bit_count()
            for kind, bit in (('free', 0), ('weighted', ((x >> 3) ^ (x >> 4)) & 1),
                              ('flat', ((x >> 2) ^ (x >> 7)) & 1)):
                key = endpoints, kind, bit
                if key not in tables or energy < tables[key][0]:
                    tables[key] = energy, 1, x
                elif energy == tables[key][0]:
                    cost, count, representative = tables[key]
                    tables[key] = cost, count + 1, representative
    for a, b in product((0, 1), repeat=2):
        for flag in (0, 1):
            assert tables[(a, b), 'weighted', flag][0] == -5 + a * b + flag
            assert tables[(a, b), 'flat', flag][0] == -5 + a * b
        assert tables[(a, b), 'free', 0][0] == -5 + a * b
    return tables


def edge_specs(job, y):
    kinds = ['weighted'] * job.weighted + ['flat'] * (len(y) - job.weighted)
    for i, edge in enumerate(job.graph.edges):
        yield edge, kinds[i] if i < len(y) else 'free', y[i] if i < len(y) else 0


def closed_count(job, y):
    graph = job.graph
    shore = nx.bipartite.color(graph)
    edges = tuple(graph.edges)
    w = sum(y[:job.weighted])
    h = sum(y[j] for j in range(job.weighted, len(y)))
    flat = len(y) - job.weighted
    a = sum(y[i] * shore[edges[i][0]] for i in range(job.weighted))
    return 3 ** (len(edges) - flat - w) * 2 ** (h + w) * (3 ** a + 3 ** (w - a))


def endpoint_minimum(job, y, table):
    entries = tuple(edge_specs(job, y))
    sectors = Counter()
    for boundary in range(1 << len(job.graph)):
        prices = [table[((boundary >> u) & 1, (boundary >> v) & 1), kind, bit]
                  for (u, v), kind, bit in entries]
        value = sum(p[0] for p in prices) - boundary.bit_count()
        sectors[value] += prod(p[1] for p in prices)
    floor = min(sectors)
    return floor, sectors[floor]


def exact_controls():
    triples = tuple(product(range(2), range(2, 4), range(4, 6)))
    instances = selected = 0
    for count in range(len(triples) + 1):
        for family in combinations(triples, count):
            job = compile_matching(2, family)
            for word in range(1 << count):
                y = feature_word(word, job)
                cost = sum(y[:job.weighted])
                assert cost % 2 == 0 and cost >= 2
                assert (cost == 2) == cover(word, family, 2)
                selected += 1
            instances += 1
    assert (instances, selected) == (256, 6561)
    print('complete two-site families and freely selected triple words', instances, selected, flush=True)

    common = ((0, 2, 4), (0, 2, 5), (0, 3, 4))
    jobs = (compile_matching(2, common + ((1, 3, 5),), 6),
            compile_matching(2, common + ((1, 2, 4),), 6),
            compile_matching(2, ((0, 2, 4), (0, 2, 5), (1, 3, 4), (1, 3, 5)), 4))
    table = enumerate_edge(jobs[0].graph)
    for job, expected in zip(jobs, ((-94, 688747536), (-92, 2505567168), (-62, 3779136)), strict=True):
        feasible = [feature_word(s, job) for s in range(1 << len(job.triples))]
        assert set(feasible) == {y for y in product((0, 1), repeat=len(job.features)) if job.valid(y)}
        floors = Counter()
        for y in feasible:
            value, count = endpoint_minimum(job, y, table)
            assert value == -5 * job.graph.number_of_edges() - len(job.graph) // 2 + sum(y[:job.weighted])
            assert count == closed_count(job, y)
            floors[value] += count
        assert (min(floors), floors[min(floors)]) == expected
        actual_covers = [(s, closed_count(job, y)) for s, y in enumerate(feasible)
                         if cover(s, job.triples, job.size)]
        if job is jobs[-1]:
            assert actual_covers == [(6, 2361960), (9, 1417176)]
        print('floor, logical multiplicity and individually decoded covers',
              *expected, actual_covers, flush=True)
    return jobs, table


if __name__ == '__main__':
    exact_controls()
