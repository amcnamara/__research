"""Attach a graph of signed equalities to a guard and recover the actual printed coordinates."""

from collections import deque
from dataclasses import dataclass
from math import isqrt

from alternating_cycle_distance_for_dense_gibbs_checks import (
    IncidenceReprint, alternating_cycles, disjoint_packet_reprint, matching_for_word, set_bits)
from matching_alias_rank_for_dense_gibbs_measurements import SplitContacts
from physical_gibbs_comparisons_on_signed_matching_sources import MatchingSource, matching_graph, read_source
from sampler_cut_mixtures import mgg_edges


def cut_size(word, edges):
    return sum(((word >> a) ^ (word >> b)) & 1 for a, b in edges)


def alias_cut_from_endpoints(split, graph, reference, target):
    """Recover the exact disagreement multigraph on the two endpoints' alternating cycles."""
    cycles = alternating_cycles(graph, reference, target)
    if split.defects(graph.old_word(reference)) or split.defects(graph.old_word(target)):
        raise ValueError("both endpoints must agree on their aliases")
    changing = [[] for _ in split.masters]
    for i, cycle in enumerate(cycles):
        rows = split.defects(graph.old_word(reference ^ cycle))
        for bit in set_bits(rows):
            changing[bit.bit_length()-1].append(i)
    if any(len(row) not in (0, 2) for row in changing):
        raise ArithmeticError("an agreeing pair cannot leave an odd or higher-arity alias")
    return cycles, tuple(tuple(row) for row in changing if row)


def minimum_cut_order(vertices, edges):
    """Return a minimum-peak order by subset dynamic programming, exponential in the vertex count."""
    if type(vertices) is not int or vertices < 0:
        raise ValueError("the vertex count must be nonnegative")
    edges = tuple(edges)
    if any(not (0 <= a < vertices and 0 <= b < vertices and a != b) for a, b in edges):
        raise ValueError("invalid cut graph")
    size = 1 << vertices
    peak = [0]*size
    last = [0]*size
    for mask in range(1, size):
        bit = min(set_bits(mask), key=lambda step: peak[mask ^ step])
        last[mask] = bit
        peak[mask] = max(cut_size(mask, edges), peak[mask ^ bit])
    mask, reverse_order = size-1, []
    while mask:
        reverse_order.append(last[mask].bit_length()-1)
        mask ^= last[mask]
    return peak[-1], tuple(reversed(reverse_order))


def guard_waypoints(parent, original_word, selections=None):
    """Advance the variable gates, then each occurrence wire, and finally the clause gates."""
    target = parent.lift(original_word, selections=selections)
    current = parent.lift()
    yield current
    n = parent.variables
    guard = parent.copies[n+1]
    routes = [[] for _ in range(n+1)]
    for v in range(1,n+1):
        companion, = parent.copies[n+1+v]
        current ^= (1 << (guard[v-1]-1)) | (1 << (companion-1))
        yield current
        routes[v].append((parent.copies[v][0], companion))
    occurrences = [iter(group[1:]) for group in parent.copies[:n+1]]
    for j,row in enumerate(parent.original):
        first_pick = 2*n+2+7*j
        for k,lit in enumerate(row):
            slack, = parent.copies[first_pick+4+k]
            routes[abs(lit)].append((next(occurrences[abs(lit)]), slack))
    for v in range(1,n+1):
        if original_word >> (v-1) & 1:
            for copy,companion in routes[v]:
                current ^= (1 << (copy-1)) | (1 << (companion-1))
                yield current
    for j in range(len(parent.original)):
        first_pick = 2*n+2+7*j
        mask = 1 << (guard[n+j]-1)
        for group in parent.copies[first_pick:first_pick+7]:
            for p in group:
                mask |= 1 << (p-1)
        current = (current & ~mask) | (target & mask)
        yield current
    if current != target:
        raise ArithmeticError("final occurrence values differ from the verified active word")


class GuardedRepairs:
    """Construct local moves on the ungrafted registered compiler from an original SAT witness."""

    def __init__(self, parent):
        self.parent = parent
        self.old = read_source(parent.clauses, parent.width)
        self.printed = disjoint_packet_reprint(self.old)
        self.split = SplitContacts.from_source(self.printed.source)
        n = self.printed.source.variables
        data = {p-1 for group in self.printed.ports for p in group}
        # The read-two tree forces every remaining original site to zero before any alias equality.
        self.graph = matching_graph(self.split.source, {i: 0 for i in range(n) if i not in data}, local_slack=True)
        alias = {p: n+j for j,p in enumerate(self.split.masters)}
        available = [iter(g) for g in self.printed.ports]
        self.logical = []
        for packet in self.old.packets:
            ports = [next(available[i])-1 for i,_ in packet]
            self.logical.append(tuple(alias.get(p, p) for p in ports))

    def representative(self, word):
        raw = self.split.equal_extension(self.printed.lift(word))
        for packet,ports in zip(self.old.packets,self.logical,strict=True):
            truth = [((word >> i) & 1) ^ b for i,b in packet]
            chosen = truth.index(1) if any(truth) else 0
            for j,p in enumerate(ports):
                if truth[j] != (j == chosen):
                    raw ^= 1 << p
        matched = matching_for_word(self.graph,raw)
        if matched is None:
            raise ArithmeticError("the locally repaired packets lost their split matching")
        return matched

    def path(self, original_word, selections=None):
        points = guard_waypoints(self.parent, original_word, selections)
        start = current = self.representative(next(points))
        flips, peak = [], 0
        for word in points:
            wanted = self.representative(word)
            for cycle in alternating_cycles(self.graph,current,wanted):
                current ^= cycle
                flips.append(cycle)
                peak = max(peak, self.split.defects(self.graph.old_word(current)).bit_count())
        return start, tuple(flips), peak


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
