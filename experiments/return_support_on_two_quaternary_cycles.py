"""Certify the original tree draw with two cycles whose edge deletion preserves connection."""

from collections import deque
from fractions import Fraction as F
from itertools import combinations, permutations

from protected_cores_in_mixed_quaternary_additions import is_crossed_mixture
from root_support_on_mixed_quaternary_additions import (
    CertifiedTreeDraw, ClosedQuaternaryLaw, DIGITS, quotient, suppress_regions,
)


CROSSED = tuple(p for p in permutations(DIGITS) if p[0] % 2 != p[2] % 2)


def crossed_weight(matrix):
    if is_crossed_mixture(matrix):
        return F(1)
    return max(min(matrix[a][b] for a, b in enumerate(f)) for f in CROSSED)


def _key(u, v):
    return (u, v) if u < v else (v, u)


def _adjacency(vertices, edges):
    graph = {v: [] for v in vertices}
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    return graph


def _tree(graph, start, excluded, end=None):
    parent = {start: None}
    queue = deque([start])
    while queue:
        v = queue.popleft()
        if v == end:
            break
        for w in graph[v]:
            if w not in parent and _key(v, w) not in excluded:
                parent[w] = v
                queue.append(w)
    return parent


def _cycle_edges(cycle):
    if len(cycle) < 3 or len(set(cycle)) != len(cycle):
        raise ValueError("each supplied cycle must have at least three distinct vertices")
    return frozenset(_key(v, cycle[i-1]) for i, v in enumerate(cycle))


def certify_pair(vertices, edges, cycles=None):
    """Use a specified pair, or test one shortest cycle through each possible edge."""
    graph = _adjacency(vertices, edges)
    if cycles is None:
        candidates = {}
        for e in edges:
            u, v = e
            parent = _tree(graph, u, {e}, v)
            if v not in parent:
                continue
            cycle = []
            while v is not None:
                cycle.append(v)
                v = parent[v]
            candidates[_cycle_edges(cycle)] = tuple(cycle)
    else:
        if len(cycles) != 2:
            raise ValueError("supply exactly two cycles")
        candidates = {_cycle_edges(c): tuple(c) for c in cycles}
        if any(not set(es).issubset(edges) for es in candidates):
            raise ValueError("supplied cycle contains an absent edge")
    weights = {e: crossed_weight(p) for e, p in edges.items()}
    weighted = [(es, c, max(weights[e] for e in es)) for es, c in candidates.items()]
    for (es, c, a), (fs, d, b) in combinations(weighted, 2):
        if a and b and set(c).isdisjoint(d):
            if len(_tree(graph, c[0], es | fs)) == len(graph):
                return a*b/32, (c, d)
    return F(0), ()


class TwoCycleRootLaw(CertifiedTreeDraw):
    """Keep the better certificate before and after stochastic series/leaf suppression."""

    def __init__(self, rows, *, names=None, cycles=None, after_suppression=False):
        self.law = ClosedQuaternaryLaw(rows, names=names)
        original = quotient(self.law)
        if cycles is None:
            initial = certify_pair(*original)
            reduced = certify_pair(*suppress_regions(*original))
            self.lower, self.cycles = max((initial, reduced), key=lambda record: record[0])
        else:
            graph = suppress_regions(*original) if after_suppression else original
            self.lower, self.cycles = certify_pair(*graph, cycles=cycles)
        if not self.lower:
            raise ValueError("no certified pair of crossed-return cycles was found")
