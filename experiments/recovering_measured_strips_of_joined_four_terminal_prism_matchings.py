"""Acquire long ladder sections and use only their joined, signed boundary tables."""

from functools import partial

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import JoinedShore
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneMatchingReference, edge, reduce_equations, unconditioned_ports,
)
from recovering_many_planar_matching_attachments_from_prism_parity_rows import support_coordinates
from signed_prism_ports_as_general_perfect_matchings import feasible, recovered_rows
from unranking_four_edge_prism_matchings_before_private_edge_pins import Exterior, Piece, detected


def recovered_columns(graph, part):
    """Recover a bare ladder of length at least three from its four two-valent corners."""
    g = graph.subgraph(part.inside)
    ends = set(part.boundary)
    if len(g) < 6 or {v for v in g if g.degree[v] == 2} != ends:
        return None
    a = min(ends)
    b = ends.intersection(g[a])
    if len(b) != 1:
        return None
    seen = set()
    columns = [(a, b.pop())]
    while True:
        v, w = columns[-1]
        if v == w or v in seen or w in seen or not g.has_edge(v, w):
            return None
        seen.update((v, w))
        u, t = set(g[v])-seen, set(g[w])-seen
        if not u and not t:
            break
        if len(u) != 1 or len(t) != 1:
            return None
        columns.append((u.pop(), t.pop()))
    if len(seen) != len(g) or set(columns[0]+columns[-1]) != ends:
        return None
    # These rungs and consecutive rail edges already saturate all degrees.
    if g.number_of_edges() != 3*len(columns)-2:
        return None
    return columns


def split(graph, bars, width):
    """Cut every recovered strip at every width columns. Keep the connector edge just once."""
    parts = []
    for columns in bars:
        if len(columns) % width:
            raise ValueError("unequal final section")
        for i in range(0, len(columns), width):
            block = columns[i:i+width]
            inside = frozenset(v for column in block for v in column)
            contacts = (block[0][0], block[-1][0], block[-1][1], block[0][1])
            joints = []
            for v in contacts:
                w, = set(graph[v])-inside
                joints.append(edge(v, w))
            parts.append(Piece(inside, tuple(joints), contacts, max(graph)+1+18*len(parts)))
    return parts


def plans(graph, labels, target, rank):
    """Try proper divisors uniformly in a layer. No segmentation or local equations supplied."""
    for size, components in detected(graph):
        bars = [c for p in components if (c := recovered_columns(graph, p))]
        if not bars:
            continue
        length = size//2
        for width in range(3, length//2+1):
            if length % width:
                continue
            parts = split(graph, bars, width)
            private, common = support_coordinates(graph, parts, labels, target, rank)
            kept = [(p, row) for p, row in zip(parts, private, strict=True) if row[2]]
            if kept:
                parts, private = zip(*kept, strict=True)
                price = common[2]+max(row[2] for row in private)
                yield (price, -len(parts), length, width), parts, private, common


def recover_strip(graph, labels, target, rank, limit):
    choices = [option for option in plans(graph, labels, target, rank) if option[0][0] <= limit]
    for key, parts, private, common in sorted(choices, key=lambda o: o[0]):
        try:
            return key, Exterior(graph, parts, private, common)
        except ValueError as err:
            if "four-terminal identity" not in str(err) and "nonplanar" not in str(err):
                raise
    raise ValueError("no passing strip sections at the given budget")


class StripShore(JoinedShore):
    def __init__(self, law, old, logical, *, limit=None):
        self.n, self.old = law.n, old
        self.tables, roots, self.constraints = recovered_rows(law, old, logical)
        self.ports, self.constant = unconditioned_ports(self.tables, roots)
        self.graph = self.ports.graph
        if not feasible(self.graph):
            raise EmptyShore("no unconditioned perfect matching")
        labels, target, self.rank = reduce_equations(self.graph, self.ports.taps, self.constraints)
        if limit is None:
            limit = (len(self.graph)+len(self.tables)).bit_length()
        if type(limit) is not int or limit < 0:
            raise ValueError("expected nonnegative strip budget")
        self.key, self.join = recover_strip(self.graph, labels, target, self.rank, limit)
        if not self.join.count:
            raise EmptyShore("strip floor empty on this shore")


class StripReference(PlaneMatchingReference):
    def __init__(self, reader, pins, observations, *, weight=None, limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        self.shore_type = partial(StripShore, limit=limit)
        ReceivedMatchingReference.__init__(self, reader, pins, self.observations, weight=weight)
        self.g = sum(s.mass() for s in self.shores)


def strip_matching_pair(printed, pins, observations, query, rng, *, limit=None):
    model = StripReference(NumberedCyclicSAT(printed), pins, observations, limit=limit)
    if model.fiber.logical_count * model.law.q > model.g:
        raise ValueError("registered two-trial test failed")
    return model.draw_pair(query, rng)
