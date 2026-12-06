"""Use the public NAE Gram receiver on the unnamed residual blocks of the color control."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random

import networkx as nx

from check_imperfect_literal_colors_on_five_use_sat import connected_fixture, scores, scramble
from passing_five_use_sat_from_imperfect_signed_literal_colors import price
from rounding_signed_rainbow_sat_without_the_coloring import passing_word


def literal_graph(rows):
    graph = nx.Graph()
    for i, row in enumerate(rows):
        graph.add_node(("row", i), kind="row")
        for lit in row:
            v = abs(lit)
            graph.add_node(("site", v), kind="site")
            for s in (v, -v):
                graph.add_node(("lit", s), kind="literal")
                graph.add_edge(("site", v), ("lit", s))
            graph.add_edge(("lit", lit), ("row", i))
    return graph


def gram_block(rows, representatives, methods):
    graph = literal_graph(rows)
    nodes_equal = nx.algorithms.isomorphism.categorical_node_match("kind", "")
    for previous, word in representatives:
        if len(graph) != len(previous):
            continue
        matcher = nx.algorithms.isomorphism.GraphMatcher(graph, previous, node_match=nodes_equal)
        if matcher.is_isomorphic():
            result = {}
            for kind, v in graph:
                if kind == "site":
                    _, mapped = matcher.mapping["lit", v]
                    result[v] = word[abs(mapped)] ^ (mapped < 0)
            return result
    for seed in range(8):
        word = passing_word(rows, coins=Random(seed))
        if word is not None and price(rows, word) == price(rows, {v: 1-b for v, b in word.items()}) == 0:
            representatives.append((graph, word))
            methods["public Gram"] += 1
            return word
    # The caller accepts at most seven names per block. Exact completion keeps
    # the guarantee invariant under all gauges and numerical rounding choices.
    names = tuple(sorted(abs(v) for kind, v in graph if kind == "site"))
    for bits in product((0, 1), repeat=len(names)):
        word = dict(zip(names, bits))
        if price(rows, word) == price(rows, {v: 1-b for v, b in word.items()}) == 0:
            representatives.append((graph, word))
            methods["bounded enumeration"] += 1
            return word
    return None


def residual_word(clauses):
    rows = list(clauses)
    sites = {abs(x) for row in rows for x in row}
    fixed = {}
    rounds = []
    while rows:
        literals = {x for row in rows for x in row}
        pure = {x for x in literals if -x not in literals}
        if not pure:
            break
        rounds.append(len(pure))
        fixed.update({abs(x): int(x > 0) for x in pure})
        rows = [row for row in rows if pure.isdisjoint(row)]

    graph = nx.Graph()
    graph.add_edges_from(pair for row in rows for pair in combinations(map(abs, row), 2))
    edge_owner = {}
    blocks = []
    for edges in nx.biconnected_component_edges(graph):
        group = list(edges)
        for u, v in group:
            edge_owner[min(u, v), max(u, v)] = len(blocks)
        blocks.append([])
    for row in rows:
        u, v = sorted(map(abs, row[:2]))
        blocks[edge_owner[u, v]].append(row)

    maps = []
    owners = defaultdict(list)
    representatives = []
    methods = Counter()
    for i, block in enumerate(blocks):
        if len(set(abs(x) for row in block for x in row)) > 7:
            return None, None
        local = gram_block(block, representatives, methods)
        if local is None:
            return None, None
        assert price(block, local) == price(block, {v: 1-b for v, b in local.items()}) == 0
        for v in local:
            owners[v].append(i)
        maps.append(local)
    remaining = set(range(len(maps)))
    while remaining:
        queue = deque([next(iter(remaining))])
        while queue:
            i = queue.popleft()
            if i not in remaining:
                continue
            remaining.remove(i)
            local = maps[i]
            shared = set(local) & fixed.keys()
            assert len(shared) <= 1
            polarity = next((local[v] ^ fixed[v] for v in shared), 0)
            for v, b in local.items():
                fixed[v] = polarity ^ b
                queue.extend(j for j in owners[v] if j in remaining)
    word = {v: fixed.get(v, 0) for v in sites}
    assert price(clauses, word) == 0
    return word, (rounds, len(rows), Counter(map(len, maps)), methods)


if __name__ == "__main__":
    for k in (1, 8):
        rows, _ = scramble(*connected_fixture(k), 525170+k)
        answer, stats = residual_word(rows)
        assert stats == ([93*k, 186*k], 610*k-1, {6: 1, 7: 61*k-1}, {"public Gram": 2})
        print("read only signed rows", k, stats, flush=True)
        scores(rows, {"peeled, glued public Gram": answer})
