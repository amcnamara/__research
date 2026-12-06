"""Verify separator discovery, full table charges and the indexed minimum independently."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from indexed_sat_prices_on_two_variable_separators import corner_rows, separator_bags, two_separator_word


def table_control():
    count = mixed = 0
    for prices in product(range(5), repeat=4):
        floor, rows = corner_rows((1, 2), prices)
        assert len(rows) == sum(v-min(prices) for v in prices)
        for bits, expected in zip(product((0, 1), repeat=2), prices, strict=True):
            assert floor+sum(not any(bits[abs(lit)-1]^(lit < 0) for lit in row) for row in rows) == expected
            count += 1
        mixed += prices[0]+prices[3] != prices[1]+prices[2]
    return count, mixed


def run_words():
    rng = Random(26333)
    scored = 0
    for i in range(1800):
        n = rng.randint(1, 8)
        rows = [tuple(rng.choice((-1, 1))*rng.randint(1, n) for _ in range(rng.randrange(5)))
                for _ in range(rng.randrange(13))]
        if rows and i%3 == 0:
            rows.extend(rows[:2])
        expected = min(sum(not any(bits[abs(lit)-1]^(lit < 0) for lit in row) for row in rows)
                       for bits in product((0, 1), repeat=n))
        scored += 2**n
        trace = []
        word, minimum = two_separator_word(rows, limit=3*len(rows)+1, bag_limit=3, prices=trace)
        assert minimum == expected and set(word) == {abs(lit) for row in rows for lit in row}
        assert sum(p.received_rows for p in trace) == sum(p.copies for p in trace)
    return scored


def bags_control():
    pairs = list(combinations(range(1, 6), 2))
    counts = Counter()
    for mask in range(1 << len(pairs)):
        graph = nx.Graph()
        graph.add_nodes_from(range(1, 6))
        graph.add_edges_from(e for i, e in enumerate(pairs) if mask >> i & 1)
        groups, tree = separator_bags(graph, 3)
        assert nx.is_forest(tree)
        assert nx.number_connected_components(tree) == nx.number_connected_components(graph)
        for a, b in graph.edges:
            assert any({a, b} <= group for group in groups.values())
        for i, j, sep in tree.edges(data="sites"):
            assert set(sep) == groups[i] & groups[j] and 1 <= len(sep) <= 2
            counts[len(sep)] += 1
        for v in graph:
            assert nx.is_connected(tree.subgraph(i for i, group in groups.items() if v in group))
    return dict(counts)


if __name__ == "__main__":
    print("exact corner evaluations, nonadditive tables", table_control(), flush=True)
    print("literal word evaluations on 1800 indexed formulas", run_words(), flush=True)
    print("one- and two-variable intersections in all 1024 graphs", bags_control(), flush=True)
