"""Check CLN-ENERGY against direct optimization on the entire graphic cycle code."""

from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations
from random import Random

from cographic_local_normals import EVEN, cut_edges, expand_vertex, valid_flows, word


def compile_costs(m, tables, unaries, constant):
    base, coeffs = 4*constant, [0]*m
    for triple, table in tables:
        base += sum(table.values())
        for bit, e in enumerate(triple):
            coeffs[e] += sum(value * (-1 if mask >> bit & 1 else 1)
                             for mask, value in table.items())
    for e, (a, b) in unaries:
        base += 2*(a+b)
        coeffs[e] += 2*(a-b)
    return base, coeffs


def shortest_paths(adj, source):
    dist, path = {source: 0}, {source: 0}
    queue = [(0, source)]
    while queue:
        cost, v = heappop(queue)
        if cost != dist[v]:
            continue
        for u, e, w in adj[v]:
            if u not in dist or cost+w < dist[u]:
                dist[u] = cost+w
                path[u] = path[v] ^ (1 << e)
                heappush(queue, (cost+w, u))
    return dist, path


def solve_join(n, edges, coeffs):
    adj = [[] for _ in range(n)]
    target = 0
    odds = 0
    for e, ((a, b), c) in enumerate(zip(edges, coeffs)):
        if c > 0:
            target |= 1 << e
            odds ^= (1 << a) ^ (1 << b)
        adj[a].append((b, e, abs(c)))
        adj[b].append((a, e, abs(c)))
    terminals = [v for v in range(n) if odds >> v & 1]
    distances = {v: shortest_paths(adj, v) for v in terminals}

    @lru_cache(None)
    def match(vs):
        # Exact finite-test oracle. The polynomial algorithm uses weighted blossom.
        if not vs:
            return 0, 0
        v, *rest = vs
        dist, path = distances[v]
        return min((dist[u]+c, path[u]^p)
                   for j, u in enumerate(rest) if u in dist
                   for c, p in [match(tuple(rest[:j]+rest[j+1:]))])

    cost, join = match(tuple(terminals))
    assert sum(abs(c) for e, c in enumerate(coeffs) if join >> e & 1) == cost
    return target ^ join, cost


def run():
    rng = Random(884011)
    k4 = list(combinations(range(4), 2))
    g6 = expand_vertex(4, k4, 2)
    g8 = expand_vertex(*g6, 5)
    graphs = [(2, [(0, 1)]*3), (2, [(0, 1)]*3+[(0, 0)]),
              (4, k4), (5, list(combinations(range(5), 2))),
              (4, [(0, 1)]*3+[(2, 3)]*3),
              (6, [(a,b) for a in range(3) for b in range(3,6)]), g6, g8]
    calls = evaluations = 0
    for n, edges in graphs:
        true_flows = valid_flows(n, edges)
        triples = sorted({cut_edges(edges, {v for v in range(n) if mask >> v & 1})
                          for mask in range(1 << n)})
        triples = [cut for cut in triples if len(cut) == 3]
        for trial in range(85):
            tables = [(cut, {w: rng.randint(-9, 9) for w in EVEN})
                      for cut in triples for _ in range(rng.randrange(3))]
            unaries = [(rng.randrange(len(edges)), (rng.randint(-8, 8), rng.randint(-8, 8)))
                       for _ in range(rng.randrange(6))]
            if trial % 9 == 0:
                tables += [(cut, {w: -v for w, v in table.items()}) for cut, table in tables]
            constant = rng.randint(-10, 10)
            base, coeffs = compile_costs(len(edges), tables, unaries, constant)
            flow, cost = solve_join(n, edges, coeffs)
            optimum, best_energy = None, None
            for y in true_flows:
                direct = (constant + sum(table[word(y, cut)] for cut, table in tables)
                          + sum(pair[y >> e & 1] for e, pair in unaries))
                signed = base + sum(c*(-1 if y >> e & 1 else 1) for e, c in enumerate(coeffs))
                assert signed == 4*direct
                if optimum is None or direct < optimum:
                    optimum = direct
                if y == flow:
                    best_energy = direct
                evaluations += 1
            assert best_energy == optimum
            assert 4*optimum == base-sum(map(abs, coeffs))+2*cost
            calls += 1
    return calls, evaluations


if __name__ == '__main__':
    print('weighted join optima and independent energy comparisons:', *run())
