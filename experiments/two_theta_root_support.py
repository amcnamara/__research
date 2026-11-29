"""Two theta subgraphs or two surviving vertex charges certify the original root draw."""

from fractions import Fraction as F
from itertools import combinations

from return_support_on_two_quaternary_cycles import _key, crossed_weight
from root_support_on_mixed_quaternary_additions import (
    CertifiedTreeDraw, ClosedQuaternaryLaw, quotient, suppress_regions,
)


def charge_floor(charges):
    ordered = [sorted(a) for a in charges.values()]
    best = max(a[0] for a in ordered)
    for a, b in combinations(ordered, 2):
        best = max(best, sum(x*y for x, y in zip(a, reversed(b))))
    return best


def theta_floor(vertices, edges, pair):
    occupied = set()
    lower = F(1,8)
    if len(pair) != 2:
        raise ValueError("two theta subgraphs are required")
    for paths in pair:
        if len(paths) != 3 or len(paths[0]) != 2:
            raise ValueError("the first of the three paths must be the marked edge")
        a, b = paths[0]
        region = {a, b}
        for path in paths:
            if len(path) < 2 or (path[0], path[-1]) != (a, b) or len(set(path)) != len(path):
                raise ValueError("the three simple paths must share their ordered ends")
            if region.intersection(path[1:-1]):
                raise ValueError("the paths must be internally disjoint")
            if any(_key(u, v) not in edges for u, v in zip(path, path[1:])):
                raise ValueError("a path edge is absent")
            region.update(path[1:-1])
        if any(len(path) < 3 for path in paths[1:]) or occupied.intersection(region):
            raise ValueError("the two theta subgraphs must be vertex-disjoint and simple")
        occupied.update(region)
        lower *= crossed_weight(edges[_key(a, b)])
    return lower


def find_pair(vertices, edges):
    import networkx as nx

    graph = nx.Graph()
    graph.add_nodes_from(vertices)
    graph.add_edges_from(edges)
    found = []
    for (a, b), matrix in edges.items():
        if not crossed_weight(matrix):
            continue
        graph.remove_edge(a, b)
        try:
            paths = list(nx.node_disjoint_paths(graph, a, b, cutoff=2))
        except nx.NetworkXNoPath:
            paths = []
        graph.add_edge(a, b)
        if len(paths) != 2:
            continue
        candidate = ((a, b), *map(tuple, paths))
        sites = {v for path in candidate for v in path}
        for previous, used in found:
            if sites.isdisjoint(used):
                return previous, candidate
        found.append((candidate, sites))
    return None


class ThetaRootLaw(CertifiedTreeDraw):
    def __init__(self, rows, *, names=None, pair=None, after_suppression=False):
        self.law = ClosedQuaternaryLaw(rows, names=names)
        initial = quotient(self.law)
        reduced = suppress_regions(*initial)
        if pair is not None:
            graph = reduced if after_suppression else initial
            self.lower = theta_floor(*graph, pair)
        else:
            self.lower = max(charge_floor(initial[0]), charge_floor(reduced[0]))
            if not self.lower:
                for graph in (initial, reduced):
                    pair = find_pair(*graph)
                    if pair is not None:
                        self.lower = theta_floor(*graph, pair)
                        break
        if not self.lower:
            raise ValueError("no positive two-charge or two-theta certificate was found")
