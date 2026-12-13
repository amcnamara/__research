"""Count independent sets via proper induced roots and four other neighbors per tap end.

The input graph needs an orientation with at most two outgoing edges per
vertex. The estimate receives only a sampler for the single registered XOR.
Expansion builds an ordinary graph. A compressed instruction is not an oracle
input and is useful separately for comparisons at huge explicit lengths.
"""
from dataclasses import dataclass
from fractions import Fraction as F

import networkx as nx

from charging_a_uniform_independent_set_count_to_one_silent_prism_rotation import (
    append_copies, odds_tree,
)
from outdegree_two_conflicts_on_reciprocal_prism_cells import compile_contacts, orientation


def open_neighborhoods(graph):
    """One tuple of rooted induced graphs per removed closed neighborhood."""
    if (not graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or any(d > 2 for _, d in graph.out_degree)
            or any(graph.has_edge(v, u) for u, v in graph.edges)):
        raise ValueError('a two-out orientation of a simple graph is required')
    g = graph.copy()
    while g:
        terminal = next(nx.attracting_components(g))
        anchor = next(u for u in g if u in terminal)
        earlier = {anchor}
        probes = []
        for v in (*g.predecessors(anchor), *g.successors(anchor)):
            walk = nx.shortest_path(g, v, anchor)
            cut = next(i for i, w in enumerate(walk) if w in earlier)
            path = walk[:cut]
            h = g.subgraph([w for w in g if w not in earlier]).copy()
            # The last vertex in the prefix lost an outgoing arc.
            assert h.out_degree(path[-1]) <= 1
            for a, b in reversed(list(zip(path, path[1:]))):
                h.remove_edge(a, b)
                h.add_edge(b, a)
            assert h.out_degree(v) <= 1 and all(k <= 2 for _, k in h.out_degree)
            part = nx.node_connected_component(h.to_undirected(as_view=True), v)
            probes.append((h.subgraph(part).copy(), v))
            earlier.add(v)
        yield anchor, tuple(probes)
        g.remove_nodes_from(earlier)


def partition_from_roots(graph, estimate):
    """Estimate takes a connected digraph and exposed vertex, returns occupation."""
    answer = F(1)
    for _, neighbors in open_neighborhoods(graph):
        vacancy = F(1)
        for g, v in neighbors:
            p = F(estimate(g, v))
            if not 0 <= p <= F(1, 2):
                raise ValueError('an occupation estimate must be clipped to [0,1/2]')
            vacancy *= 1 - p
        answer *= 1 + 1/vacancy
    return answer


def threshold_tree(pivot, slack):
    """Approximate 1/(23(1-z)) in absolute error at most slack/256."""
    x = 1/(23*(1-F(pivot)))
    leaves = 0
    while x < F(1, 3):
        x *= 2
        leaves += 1
    choices = []
    error = F(1, 3)
    while error > slack/256:
        side = next(w for w in (F(1, 2), F(3, 5), F(2, 3), F(4, 5), F(1))
                    if F(1, 3) <= w/x-1 <= F(2, 3))
        choices.append(side)
        x = side/x-1
        error *= F(9, 16)
    tree = odds_tree(F(1, 2))
    for w in reversed(choices):
        next_tree = odds_tree(w)
        append_copies(next_tree, 0, tree, 0, 1)
        tree = next_tree
    for _ in range(leaves):
        tree.add_edge(len(tree), 0)
    return tree


BIAS = F(24**73, 23**74)
CENTER = F(1, 24)


def boost(tree):
    g = odds_tree(BIAS)
    append_copies(g, 0, tree, 0, 73)
    return g


def mark_pair(tree):
    """Four children per marked endpoint. Each gets twelve disjoint copies."""
    child = odds_tree(1)
    append_copies(child, 0, tree, 0, 12)
    out = nx.DiGraph([(0, 1)])
    for v in (0, 1):
        append_copies(out, v, child, 0, 4)
    return out


@dataclass(frozen=True)
class QuarterProbe:
    graph: nx.DiGraph
    root: object
    pivot: F
    slack: F

    def __post_init__(self):
        if not 0 <= self.pivot <= F(1, 2) or not 0 < self.slack < 1:
            raise ValueError('bad pivot or slack')
        if (self.graph.out_degree(self.root) >= 2
                or any(k > 2 for _, k in self.graph.out_degree)):
            raise ValueError('a free outgoing slot is required')

    def depth(self):
        gap, depth = self.slack/32, 0
        while gap < F(1, 10000):
            gap *= 9
            depth += 2
        return depth + 8

    def size(self):
        n = len(threshold_tree(self.pivot, self.slack)) + len(self.graph)
        b = len(odds_tree(BIAS))
        for _ in range(self.depth()):
            n = b + 73*n
        return 10 + 96*n

    def initial(self):
        g = threshold_tree(self.pivot, self.slack)
        append_copies(g, 0, self.graph, self.root, 1)
        return g

    def expand(self, cap=None):
        if cap is not None and self.size() > cap:
            raise ValueError('query exceeds explicit diagnostic size')
        g = self.initial()
        for _ in range(self.depth()):
            g = boost(g)
        g = mark_pair(g)
        assert len(g) == self.size()
        return g

    def program(self):
        return compile_contacts(self.expand(), (0, 1), inverted=True)[1].program


def threshold_count(graph, epsilon, compare):
    """Compare receives a QuarterProbe and returns whether occupation exceeds pivot."""
    if not 0 < epsilon < 1:
        raise ValueError('require 0 < epsilon < 1')
    slack = F(epsilon)/(8*max(1, len(graph)-1))

    def estimate(g, v):
        lo, hi = F(0), F(1, 2)
        while hi-lo > slack:
            z = (lo+hi)/2
            if compare(QuarterProbe(g, v, z, slack)):
                lo = z
            else:
                hi = z
        return (lo+hi)/2

    return partition_from_roots(graph, estimate)


def count(graph, epsilon, failure, sample):
    """Sample receives the explicit program, returning an independent physical XOR.

    The supplied sampler must obtain TV error at most 1/4 on the registered
    measured realization of each program, including the specified inversion.
    """
    if not 0 < failure < 1 or not 0 < epsilon < 1:
        raise ValueError('failure and accuracy must be in (0,1)')
    n = max(1, len(graph)-1)
    calls = n*(4*n // F(epsilon)).bit_length()
    shots = 1250*(calls // F(failure)).bit_length()

    def compare(probe):
        program = probe.program()
        ones = sum(1-sample(program) for _ in range(shots))
        return 18*ones > 11*shots

    return threshold_count(orientation(graph), epsilon, compare)
