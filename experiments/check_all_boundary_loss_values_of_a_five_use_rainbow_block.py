"""Exact local minima on all 30-bit boundaries, with independent attaining assignments."""

from collections import Counter
from functools import cache
from itertools import product

import networkx as nx
import numpy as np

from exactly_five_uses_for_sat_with_a_signed_rainbow_witness import five_block


def graph_data():
    edges, rows = five_block()
    vertices = tuple(product(range(3), repeat=3))
    indices = {u:i for i,u in enumerate(vertices)}
    graph = nx.Graph()
    graph.add_nodes_from(range(27))
    graph.add_edges_from((indices[u], indices[v]) for u,v in edges[:108])
    triangles = []
    for row in rows[:18:2]:
        names = [abs(x)-1 for x in row]
        tri = {indices[u] for j in names for u in edges[j]}
        assert len(tri) == 3
        triangles.append((sum(1<<v for v in tri), row))
    assert (len(graph), graph.number_of_edges()) == (27,108)
    return edges, rows, indices, graph, triangles


def position_masks(edges, indices):
    tables = []
    for j in range(3):
        ports = edges[108+10*j:118+10*j]
        table = {}
        for pair in range(1024):
            mask = (1<<27)-1
            for i,(u,v) in enumerate(ports):
                inward = v if pair >> i & 1 else u
                mask &= ~(1<<indices[inward])
            count, _ = table.get(mask, (0,pair))
            table[mask] = count+1, pair
        assert len(table) == 36
        tables.append(table)
    return tables


def attaining_word(port_word, protected, edges, indices, triangles):
    bits = np.zeros(1+len(edges),dtype=np.uint8)
    for i,(u,_) in enumerate(edges,1):
        bits[i] = ((port_word >> (i-109)) & 1 if 109 <= i <= 138
                   else (protected >> indices[u]) & 1)
    for mask,cycle in triangles:
        if protected & mask == 0:
            for literal in cycle:
                bits[abs(literal)] = literal > 0
    return bits


def all_boundaries():
    edges,rows,indices,graph,triangles = graph_data()
    eligible = {(1<<27)-1:(1,0)}
    for j,pairs in enumerate(position_masks(edges,indices)):
        combined = {}
        for m,(n,w) in eligible.items():
            for p,(count,pair) in pairs.items():
                new = m&p
                old, _ = combined.get(new,(0,0))
                combined[new] = old+n*count, w | pair<<(10*j)
        eligible = combined
        assert len(eligible) == (36,720,15552)[j]

    maximal = [sum(1<<v for v in s) for s in nx.find_cliques(nx.complement(graph))]
    assert Counter(m.bit_count() for m in maximal) == {4:54,7:27,9:9}
    adjacent = [sum(1<<u for u in graph[v]) for v in range(27)]
    @cache
    def alpha(mask):
        if mask == 0:
            return 0
        bit = mask & -mask
        residual = mask ^ bit
        return max(alpha(residual),1+alpha(residual & ~adjacent[bit.bit_length()-1]))

    counts = Counter()
    words = []
    targets = []
    for mask,(count,example) in eligible.items():
        winner = max((mask&m for m in maximal),key=int.bit_count)
        size = alpha(mask)
        assert winner.bit_count() == size
        words.append(attaining_word(example,winner,edges,indices,triangles))
        targets.append(9-size)
        counts[9-size] += count
    data = np.stack(words)
    losses = np.zeros(len(data),dtype=np.int16)
    for r in rows:
        losses += np.all(data[:,np.abs(r)] == (np.asarray(r)<0),axis=1)
    assert np.array_equal(losses,targets)
    expected = (24768,1346624,28978176,239918080,503395072,269707776,30371328)
    assert tuple(counts[k] for k in sorted(counts)) == expected and sum(expected) == 2**30
    same = []
    for q in range(32):
        bad = {indices[v if q>>(i%5)&1 else u] for i,(u,v) in enumerate(edges[108:138])}
        mask = ((1<<27)-1) ^ sum(1<<x for x in bad)
        same.append(9-alpha(mask))
    assert min(same) == 1 and min(same[q] for q in range(1,32,2)) == 2
    print("exact boundary loss histogram",expected,flush=True)
    print("induced subgraphs and independent full block evaluations",len(eligible),len(rows)*len(words),flush=True)
    print("uniform five-bit banks by exact cost",dict(sorted(Counter(same).items())),flush=True)
    return same


if __name__ == "__main__":
    all_boundaries()
