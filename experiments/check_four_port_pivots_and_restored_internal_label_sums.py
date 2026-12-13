"""Signed pivot, all-state crossover and exact two-attachment restoration checks."""

from collections import Counter
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_boundary_first_sampling_on_measured_prism_ladders import JOINT, MARKS, PORTS, twin
from learning_pfaffian_signs_on_actual_matchings import perfect_matchings
from recovering_many_planar_matching_attachments_from_prism_parity_rows import keys
from unranking_four_edge_prism_matchings_before_private_edge_pins import EVEN, defect, locate, untwist


def profiles():
    compiled = {}
    cases = Counter()
    invalid = 0
    for values in product((-1, 0, 2), repeat=8):
        table = dict(zip(EVEN, values, strict=True))
        g, entries = nx.Graph(), {}
        if defect(table):
            try:
                untwist(g, entries, 0, table)
            except ValueError as e:
                assert "identity" in str(e)
                invalid += 1
                continue
            raise AssertionError("nonzero defect was admitted")
        scale = untwist(g, entries, 0, table)
        if scale is None:
            assert not any(values)
            continue
        pivot = next(i for i in reversed(EVEN) if table[i])
        assert scale == table[pivot]**3
        cases[pivot] += 1
        if pivot not in compiled:
            assert nx.check_planarity(g)[0]
            compiled[pivot] = []
            for s in range(16):
                order = sorted(v for v in g if v >= 4 or not s >> v & 1)
                kept = [e for e in keys(g) if all(x in order for x in e)]
                reduced = [(order.index(a), order.index(b)) for a, b in kept]
                compiled[pivot].append([[e for j, e in enumerate(kept) if m >> j & 1]
                                        for m in perfect_matchings(len(order), reduced)])
        for s, words in enumerate(compiled[pivot]):
            total = sum(prod(entries[e] for e in w) for w in words)
            assert total == scale * table.get(s, 0)
    assert set(cases) == set(EVEN)
    print("signed pivot cases", dict(cases), "zero", 1, "invalid", invalid)


def trace():
    rng = Random(94100)
    source, blocks = twin()
    stats = Counter()
    for j in range(10):
        p = dict(enumerate(rng.sample(list(source), len(source))))
        g = nx.relabel_nodes(source, p)
        edges = keys(g)
        desired = {}
        for i, d in enumerate(blocks):
            for a, b in MARKS:
                desired[tuple(sorted((p[d[a]], p[d[b]])))] = 1 << i
            a, b = JOINT
            desired[tuple(sorted((p[d[a]], p[d[b]])))] = 4
        desired[tuple(sorted((p[3], p[15])))] = 4
        gauges = [rng.randrange(8) for _ in g]
        offset = 0
        for x in gauges:
            offset ^= x
        def mix(x):
            return x ^ (x >> 1)
        labels = {e: mix(desired.get(e, 0)) ^ gauges[e[0]] ^ gauges[e[1]] for e in edges}
        eligible = []
        for m in perfect_matchings(len(g), edges):
            s = 0
            for k, e in enumerate(edges):
                if (m >> k) & 1:
                    s ^= labels[e]
            eligible.append((m, s))
        for raw in range(8):
            target = mix(raw) ^ offset
            model = locate(g, labels, target, 3, 2)
            support = {m for m, s in eligible if s == target}
            assert len(support) == model.count
            assert len(model.mapping) == 4 and len(model.cells) == 2
            stats["targets"] += 1
            for pattern in product((-1, 0, 1), repeat=4):
                yes = {e for e, z in zip(model.mapping, pattern, strict=True) if z == 1}
                no = {e for e, z in zip(model.mapping, pattern, strict=True) if z == 0}
                expected = sum(all(m >> edges.index(e) & 1 for e in yes)
                               and all(not m >> edges.index(e) & 1 for e in no) for m in support)
                assert model.restricted(yes, no) == expected
                stats["exterior"] += 1
                if -1 not in pattern and expected:
                    states, need, local, right = model.conditional(yes)
                    assert right[0][need] == expected
                    stats["two live shared labels"] += int(all(min(x) > 0 for x in local))
                    stats["zero local label"] += int(any(min(x) == 0 for x in local))
            restored = set()
            for k in range(model.count):
                mate = model.unrank(k)
                restored.add(sum(1 << i for i, (a, b) in enumerate(edges) if mate[a] == b))
            assert support == restored
            stats["restored"] += len(restored)
    assert stats["two live shared labels"] and stats["zero local label"]
    print("boundary-first census", dict(stats))


if __name__ == "__main__":
    profiles()
    trace()
