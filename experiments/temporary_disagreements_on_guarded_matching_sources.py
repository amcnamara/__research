"""Attach a graph of signed equalities to a guard and recover the actual printed coordinates."""

from collections import deque
from dataclasses import dataclass
from math import isqrt

from alternating_cycle_distance_for_dense_gibbs_checks import IncidenceReprint, disjoint_packet_reprint
from physical_gibbs_comparisons_on_signed_matching_sources import MatchingSource
from sampler_cut_mixtures import mgg_edges


def cut_size(word, edges):
    return sum(((word >> a) ^ (word >> b)) & 1 for a, b in edges)


@dataclass(frozen=True)
class GuardAttachment:
    original: MatchingSource
    reprint: IncidenceReprint
    guard: int
    vertices: int
    edges: tuple

    def lift(self, old_word):
        if type(old_word) is not int or not 0 <= old_word < 1 << self.original.variables:
            raise ValueError("old word is outside the source")
        graph_word = ((1 << self.vertices)-1) * ((old_word >> self.guard) & 1)
        return self.reprint.lift(old_word | (graph_word << self.original.variables))

    def decode(self, raw):
        return self.reprint.decode(raw) % (1 << self.original.variables)

    def translate(self, old_row):
        n = self.original.variables
        if type(old_row) is not int or not 0 <= old_row < 1 << (n+1):
            raise ValueError("the affine row is outside the old width")
        return self.reprint.translate((old_row % (1 << n)) | ((old_row >> n) << (n+self.vertices)))

    def majority(self, raw):
        """Read graph spins on any raw word, using zero on a tied cycle."""
        word = 0
        for i, group in enumerate(self.reprint.ports[self.original.variables:]):
            ones = sum((raw >> (p-1)) & 1 for p in group)
            word |= int(2*ones > len(group)) << i
        return word

    def split_ports(self, split):
        """Locate each logical singleton in the old packets, the attachment and the graph edges."""
        if split.original != self.reprint.source:
            raise ValueError("use the split of this printed source")
        width = self.reprint.source.variables
        logical = {p: width+j for j, p in enumerate(split.masters)}
        unused = [iter(group) for group in self.reprint.ports]

        def port(i):
            p = next(unused[i])-1
            return logical.get(p, p)

        packets = tuple(tuple((port(i), flip) for i, flip in packet) for packet in self.original.packets)
        n = self.original.variables
        pairs = [(port(self.guard), port(n))]
        pairs.extend((port(n+a), port(n+b)) for a, b in self.edges)
        return packets, tuple(pairs)


def attach_graph(original, guard, vertices, edges):
    if type(guard) is not int or not 0 <= guard < original.variables:
        raise ValueError("invalid named old guard")
    if sum(i == guard for p in original.packets for i, _ in p) < 2:
        raise ValueError("attach to an existing old variable cycle")
    if type(vertices) is not int or vertices < 1:
        raise ValueError("a graph must have a positive number of vertices")
    edges = tuple(tuple(e) for e in edges)
    neighbors = [[] for _ in range(vertices)]
    for a, b in edges:
        if a == b or any(type(i) is not int or not 0 <= i < vertices for i in (a, b)):
            raise ValueError("a graph edge requires different vertices")
        neighbors[a].append(b)
        neighbors[b].append(a)
    seen, queue = {0}, deque([0])
    while queue:
        for v in neighbors[queue.popleft()]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    if len(seen) != vertices:
        raise ValueError("the equality graph must be connected")
    n = original.variables
    equalities = [(guard, n), *((n+a, n+b) for a, b in edges)]
    reprint = disjoint_packet_reprint(original, added_sites=vertices, equalities=equalities)
    return GuardAttachment(original, reprint, guard, vertices, edges)


def expander_for_guard(original, guard):
    """Select a linear-sized square with room for the entropy of every old state."""
    minimum = max(128, 16*(original.variables+len(original.packets)+1))
    side = 1+isqrt(minimum-1)
    return attach_graph(original, guard, side**2, mgg_edges(side))
