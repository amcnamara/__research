"""Sample physical square choices via the primal and complementary dual terminal paths."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb

import networkx as nx

from check_paid_clique_prefixes_and_original_permission_words import permission_graph
from planar_reliability_from_bare_hall_permissions import (
    BareHallReliability, connected_edge_state, dyadic_bits, orbits, possible,
)


@dataclass(frozen=True)
class TerminalBlock:
    ids: tuple
    graph: tuple


def terminal_blocks(vertices, edges, source, sink):
    """Blocks and local terminals on the two-vertex path in the block-cut tree."""
    if source == sink:
        return {}
    parallel = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        if u != v:
            parallel[min(u, v), max(u, v)].append(i)
    simple = nx.Graph()
    simple.add_nodes_from(range(vertices))
    simple.add_edges_from(parallel)
    incidence = nx.Graph()
    incidence.add_nodes_from(range(vertices))
    block_edges = {}
    for block_node, pairs in enumerate(nx.biconnected_component_edges(simple), vertices):
        ids = []
        members = set()
        for u, v in pairs:
            ids.extend(parallel[min(u, v), max(u, v)])
            members.update((u, v))
        block_edges[block_node] = tuple(sorted(ids))
        incidence.add_edges_from((block_node, u) for u in members)
    path = nx.shortest_path(incidence, source, sink)
    result = {}
    for j in range(1, len(path), 2):
        ids = block_edges[path[j]]
        names = sorted({v for e in ids for v in edges[e]})
        local = {v: i for i, v in enumerate(names)}
        pairs = tuple((local[edges[e][0]], local[edges[e][1]]) for e in ids)
        graph = len(local), pairs, local[path[j-1]], local[path[j+1]]
        result[ids] = TerminalBlock(ids, graph)
    return result


def joint_choices(primal, dual):
    """Local switch strings that satisfy both actual terminal tests on one block."""
    v, edges, s, t = primal.graph
    f, dual_edges, first, second = dual.graph
    for state in range(1 << len(edges)):
        if possible(v, (e for i, e in enumerate(edges) if (state >> i) & 1), s, t):
            if possible(f, (e for i, e in enumerate(dual_edges) if not (state >> i) & 1), first, second):
                yield state


class OffFaceHall:
    def __init__(self, n, permissions):
        self.chart = BareHallReliability(n, permissions)
        self.common = ()
        self.single = ()
        self.free = ()
        if self.chart.constant is not None:
            return
        if self.chart.twice_genus:
            raise ValueError("the recovered rotation has positive genus")
        first, second = self.chart.corners
        faces, face = orbits([d ^ 1 for d in self.chart.rho])
        self.primal = self.chart.vertices, self.chart.edges, self.chart.source, self.chart.sink
        dual_edges = [(face[2*e], face[2*e+1]) for e in range(self.chart.h)]
        self.dual = len(faces), dual_edges, face[first], face[second]
        primal, dual = terminal_blocks(*self.primal), terminal_blocks(*self.dual)
        both = sorted(primal.keys() & dual.keys())
        self.common = tuple((primal[key], dual[key]) for key in both)
        self.single = tuple((block, is_dual) for blocks, other, is_dual in (
            (primal, dual, False), (dual, primal, True),
        ) for key, block in blocks.items() if key not in other)
        # Distinct primal and dual edge blocks in a sphere are disjoint. Check
        # the physical IDs before treating any two local states as independent.
        assigned = [e for ids in primal.keys() | dual.keys() for e in ids]
        if len(set(assigned)) != len(assigned):
            raise ValueError("inconsistent primal and dual edge blocks")
        self.free = tuple(sorted(set(range(self.chart.h)) - set(assigned)))

    @classmethod
    def from_numbered_rows(cls, vertices, rows):
        """Read the two-clique layout from the registered repeatable signed clause stream."""
        n = (vertices - 1)//2
        graph, _ = permission_graph(rows, comb(vertices, 2))
        permissions = 0
        for k, (i, j) in enumerate(combinations(range(vertices), 2)):
            enabled = (graph >> k) & 1
            if i < n <= j < 2*n:
                permissions |= enabled << (n*i + j - n)
            elif enabled != (j < 2*n):
                raise ValueError("the fixed clique or padding permissions have changed")
        return cls(n, permissions)

    def estimate_mass(self, estimator, relative_error=Fraction(1, 100), failure=Fraction(1, 100)):
        if not 0 < relative_error < 1 or not 0 < failure < 1:
            raise ValueError("relative error and failure probability must be between zero and one")
        if self.chart.constant is not None:
            return Fraction(self.chart.constant)
        mass = Fraction(1)
        for primal, dual in self.common:
            total = sum(1 for _ in joint_choices(primal, dual))
            mass *= Fraction(total, 1 << len(primal.ids))
        count = len(self.single)
        for block, _ in self.single:
            estimate = estimator(*block.graph, Fraction(relative_error)/(4*count), Fraction(failure)/count)
            mass *= max(Fraction(0), min(Fraction(1), Fraction(estimate)))
        return mass

    def conditioned(self, rng, estimator, epsilon=Fraction(1, 100)):
        """Return the full matching and its Hall word, with additive TV error epsilon."""
        if not 0 < epsilon < 1:
            raise ValueError("epsilon must lie strictly between zero and one")
        if self.chart.constant is not None:
            return self.chart.named(rng.getrandbits(self.chart.h)) if self.chart.constant else None
        budget = Fraction(epsilon)/max(1, len(self.common) + len(self.single))
        state = 0
        for primal, dual in self.common:
            options = tuple(joint_choices(primal, dual))
            if not options:
                return None
            bits = dyadic_bits(len(options)/budget)
            index = (rng.getrandbits(bits)*len(options)) >> bits
            local = options[index]
            state |= sum(((local >> i) & 1) << e for i, e in enumerate(primal.ids))
        for block, dual in self.single:
            local = connected_edge_state(*block.graph, rng, estimator, budget)
            if local is None:
                return None
            for i, e in enumerate(block.ids):
                state |= (((local >> i) & 1) ^ dual) << e
        free_bits = rng.getrandbits(len(self.free))
        state |= sum(((free_bits >> i) & 1) << e for i, e in enumerate(self.free))
        answer = self.chart.named(state)
        if answer is None:
            raise ValueError("the sampled state did not preserve deficiency")
        return answer
