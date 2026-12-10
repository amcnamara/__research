"""Sample physical square choices via the primal and complementary dual terminal paths."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from heapq import nlargest
from itertools import combinations
from math import comb

import networkx as nx

from check_paid_clique_prefixes_and_original_permission_words import permission_graph
from planar_reliability_from_bare_hall_permissions import (
    BareHallReliability, connected_edge_state, contracted, dyadic_bits, orbits, possible, write_corners,
)


@dataclass(frozen=True)
class TerminalBlock:
    ids: tuple
    graph: tuple

    def residual(self, pins, dual):
        v, edges, s, t = self.graph
        fixed, free = [], []
        for i, e in enumerate(self.ids):
            if e in pins:
                fixed.append(i)
            else:
                free.append(i)
        order = [edges[i] for i in fixed + free]
        states = [pins[self.ids[i]] ^ dual for i in fixed]
        # A loop created by contraction still names a physical square with a fair bit.
        return contracted(v, order, s, t, states, keep_loops=True), tuple(self.ids[i] for i in free)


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


def place_bits(ids, local):
    return sum(((local >> i) & 1) << e for i, e in enumerate(ids))


def exact_fair_connectivity(vertices, edges, source, sink, relative_error, failure):
    """Exact small-block callback. Larger single-sided blocks can use a reliability FPRAS."""
    if source == sink:
        return Fraction(1)
    edges = tuple((u, v) for u, v in edges if u != v)
    total = 1 << len(edges)
    connected = sum(possible(vertices, (e for i, e in enumerate(edges) if (s >> i) & 1), source, sink)
                    for s in range(total))
    return Fraction(connected, total)


def joint_choices(primal, dual, pins=None):
    """Local switch strings that satisfy both actual terminal tests on one block."""
    v, edges, s, t = primal.graph
    f, dual_edges, first, second = dual.graph
    pins = {} if pins is None else pins
    free = tuple(i for i, e in enumerate(primal.ids) if e not in pins)
    fixed = sum(pins[e] << i for i, e in enumerate(primal.ids) if e in pins)
    for assignment in range(1 << len(free)):
        state = fixed | place_bits(free, assignment) if pins else assignment
        if possible(v, (e for i, e in enumerate(edges) if (state >> i) & 1), s, t):
            if possible(f, (e for i, e in enumerate(dual_edges) if not (state >> i) & 1), first, second):
                yield state


def split_common_face_with_triangle(n, permissions):
    """Convert a raw cofacial instance into a strict off-face instance of mass 7/8 times its old mass."""
    chart = BareHallReliability(n, permissions)
    if chart.constant is not None or chart.reason or chart.source == chart.sink:
        raise ValueError("expected distinct connected terminals marked on a common spherical face")
    rotations, owner = orbits(chart.rho)
    old, target = chart.corners
    first = len(chart.rho)
    source = list(rotations[owner[old]])
    at = source.index(old) + 1
    rotations[owner[old]] = tuple(source[:at] + [first, first+5] + source[at:])
    rotations.extend(((first+1, first+2), (first+3, first+4)))
    return write_corners(rotations, first, target)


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
        """Read the registered signed clause stream in one pass, in any row order."""
        n = (vertices - 1)//2
        edge_count = comb(vertices, 2)
        # Every programming row contains a private name beyond every static row.
        suffix = nlargest(8*edge_count, rows, key=lambda row: max(map(abs, row)))
        graph, _ = permission_graph(suffix, edge_count)
        permissions = 0
        for k, (i, j) in enumerate(combinations(range(vertices), 2)):
            enabled = (graph >> k) & 1
            if i < n <= j < 2*n:
                permissions |= enabled << (n*i + j - n)
            elif enabled != (j < 2*n):
                raise ValueError("the fixed clique or padding permissions have changed")
        return cls(n, permissions)

    def _checked_pins(self, pins):
        pins = {} if pins is None else dict(pins)
        if any(not isinstance(e, int) or not 0 <= e < self.chart.h or b not in (0, 1)
               or not isinstance(b, int) for e, b in pins.items()):
            raise ValueError("each pin must give a binary state at an existing square")
        return pins

    def estimate_mass(self, estimator=exact_fair_connectivity, relative_error=Fraction(1, 100),
                      failure=Fraction(1, 100), *, pins=None):
        """Probability of success conditional on the supplied physical square bits."""
        if not 0 < relative_error < 1 or not 0 < failure < 1:
            raise ValueError("relative error and failure probability must be between zero and one")
        pins = self._checked_pins(pins)
        if self.chart.constant is not None:
            return Fraction(self.chart.constant)
        mass = Fraction(1)
        for primal, dual in self.common:
            total = sum(1 for _ in joint_choices(primal, dual, pins))
            if not total:
                return Fraction(0)
            mass *= Fraction(total, 1 << sum(e not in pins for e in primal.ids))
        count = len(self.single)
        for block, dual in self.single:
            graph, _ = block.residual(pins, dual)
            if not possible(*graph):
                return Fraction(0)
            if graph[2] == graph[3]:
                continue
            estimate = estimator(*graph, Fraction(relative_error)/(4*count), Fraction(failure)/count)
            mass *= max(Fraction(0), min(Fraction(1), Fraction(estimate)))
        return mass

    def conditioned(self, rng, estimator=exact_fair_connectivity, epsilon=Fraction(1, 100), *, pins=None):
        """Return the full matching and its Hall word, with additive TV error epsilon."""
        if not 0 < epsilon < 1:
            raise ValueError("epsilon must lie strictly between zero and one")
        pins = self._checked_pins(pins)
        state = sum(b << e for e, b in pins.items())
        if self.chart.constant is not None:
            if not self.chart.constant:
                return None
            free = tuple(e for e in range(self.chart.h) if e not in pins)
            state |= place_bits(free, rng.getrandbits(len(free)))
            return self.chart.named(state)
        budget = Fraction(epsilon)/max(1, len(self.common) + len(self.single))
        for primal, dual in self.common:
            options = tuple(joint_choices(primal, dual, pins))
            if not options:
                return None
            bits = dyadic_bits(len(options)/budget)
            index = (rng.getrandbits(bits)*len(options)) >> bits
            local = options[index]
            state |= place_bits(primal.ids, local)
        for block, dual in self.single:
            graph, private = block.residual(pins, dual)
            local = connected_edge_state(*graph, rng, estimator, budget)
            if local is None:
                return None
            state |= place_bits(private, ~local if dual else local)
        free = tuple(e for e in self.free if e not in pins)
        state |= place_bits(free, rng.getrandbits(len(free)))
        answer = self.chart.named(state)
        if answer is None:
            raise ValueError("the sampled state did not preserve deficiency")
        return answer
