"""Compare the indexed auxiliary price with every demanded subset of a six-use conflict root."""

from collections import Counter
from itertools import product

import networkx as nx

from positive_prices_at_six_use_sat_conflict_roots import priced_literals


def local_prices(graph):
    size = len(graph)
    stable = [wanted for wanted in range(1 << size)
              if all(not (wanted >> a & wanted >> b & 1) for a, b in graph.edges)]
    lost = [min((wanted & ~allowed).bit_count() for allowed in stable) for wanted in range(1 << size)]
    underpriced = False
    trials = 0
    for doubled in (False, True):
        labels, sides, last = priced_literals(graph, 0, doubled=doubled)
        costs = [size+1] * (1 << size)
        for values in range(1 << last):
            def truth(literal):
                return ((values >> (abs(literal)-1)) & 1) ^ (literal < 0)
            active = sum(truth(lit) << i for i, lit in labels.items())
            side_loss = sum(not any(map(truth, row)) for row in sides)
            for wanted, current in enumerate(costs):
                costs[wanted] = min(current, side_loss+(wanted & ~active).bit_count())
                trials += 1
        if doubled:
            assert costs == lost
        else:
            assert all(p <= q for p, q in zip(costs, lost, strict=True))
            underpriced = costs != lost
    extended, auxiliaries, ceiling = priced_literals(graph, 0, masks=True)
    assert tuple(auxiliaries[:len(sides)]) == sides
    assert len(extended) == size == ceiling-last
    assert set(auxiliaries[len(sides):]) == {(-extended[i], labels[i]) for i in graph}
    rank = 1+len(sides)-last
    assert rank in (0, 1) and 1+len(auxiliaries)-ceiling == rank
    degree = sorted(dict(graph.degree()).values())
    assert underpriced == (degree == [2, 2, 3, 3, 3, 3])
    return rank, underpriced, trials, len(stable)


def all_roots():
    counts = Counter()
    for n in range(1, 7):
        for left in range(1, max(1, n//2)+1):
            edges = tuple(product(range(left), range(left, n)))
            for mask in range(1 << len(edges)):
                graph = nx.Graph()
                graph.add_nodes_from(range(n))
                graph.add_edges_from(e for j, e in enumerate(edges) if mask >> j & 1)
                if nx.is_connected(graph):
                    rank, under, trials, stable = local_prices(graph)
                    counts.update(roots=1, unicyclic=rank, unit_underprices=int(under),
                                  demand_prices=trials, stable_mask_lifts=stable)
    assert counts["unit_underprices"] == 9
    return counts


if __name__ == "__main__":
    print("all local graphs and literal cost comparisons:", dict(all_roots()), flush=True)
