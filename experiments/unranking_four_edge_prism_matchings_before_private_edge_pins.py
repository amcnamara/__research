"""Find four-terminal matching regions, test signed identities, and sample the exterior first."""

from collections import defaultdict
from dataclasses import dataclass
from functools import partial, reduce
from itertools import combinations
from operator import xor

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import JoinedShore
from optimal_source_words_from_regular_leaf_pairs import fwht
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneMatchingReference, SignedPlane, edge, reduce_equations, unconditioned_ports,
)
from recovering_many_planar_matching_attachments_from_prism_parity_rows import (
    PlaneSum, keys, sign, support_coordinates,
)
from recovering_three_edge_matching_attachments_on_numbered_prism_shores import three_shores
from signed_prism_ports_as_general_perfect_matchings import feasible, recovered_rows


EVEN = (0, 3, 5, 6, 9, 10, 12, 15)


def defect(w):
    return w[0]*w[15] - w[3]*w[12] + w[5]*w[10] - w[6]*w[9]


def untwist(g, entries, start, table):
    """Four stubs meet the exterior. Each nonzero table contributes a cubic common scale."""
    if defect(table):
        raise ValueError("four-terminal identity failed")
    pivot = next((s for s in reversed(EVEN) if table[s]), None)
    if pivot is None:
        return None
    p = table[pivot]

    def link(u, v, value):
        g.add_edge(u, v)
        entries[edge(u, v)] = value

    def pair(i, j):
        return table[pivot ^ (1 << i) ^ (1 << j)]

    inner = start+4
    for i in range(4):
        u = start+i
        if (pivot >> i) & 1:
            link(u, start+8+i, 1)
            u = start+8+i
        link(u, inner+i, p)
        j = (i+1) % 4
        link(inner+i, inner+j, p*pair(i, j))

    # Planar crossover for the two diagonals. All four occupied contributes minus one.
    a, b, c, d, u, v = range(start+12, start+18)
    link(u, v, -1)
    for i, j in ((a, u), (b, u), (c, v), (d, v), (a, d), (b, c)):
        link(i, j, 1)
    link(inner, a, pair(0, 2))
    link(inner+1, b, pair(1, 3))
    link(inner+2, c, p)
    link(inner+3, d, p)
    return p**3


@dataclass
class Piece:
    inside: frozenset
    joints: tuple
    boundary: tuple
    start: int


def detected(graph):
    """Group edges on squares, then try all simultaneous four-port groups of a given order."""
    if any(True for _ in three_shores(graph)):
        raise ValueError("this test uses a cubic graph without proper smaller cuts")
    support = nx.Graph()
    for u, v in graph.edges:
        if any(x != y and graph.has_edge(x, y) for x in graph[u] if x != v
               for y in graph[v] if y != u):
            support.add_edge(u, v)
    layers = defaultdict(list)
    for group in nx.connected_components(support):
        if len(group) % 2:
            continue
        cuts = [(u, v) for u in group for v in graph[u] if v not in group]
        if len(cuts) != 4 or len(set().union(*cuts)) != 8:
            continue
        inner = graph.subgraph(group).copy()
        outer = dict(cuts)
        apex = max(graph)+1
        inner.add_edges_from((apex, v) for v in outer)
        ok, embedding = nx.check_planarity(inner)
        if not ok:
            continue
        contacts = tuple(embedding.neighbors_cw_order(apex))
        ports = tuple(edge(v, outer[v]) for v in contacts)
        row = layers[len(group)]
        row.append(Piece(frozenset(group), ports, contacts, apex+18*len(row)))
    yield from sorted(layers.items())


def inverse(values):
    """Return ordinary label counts from signed sums, even when some entries vanish."""
    amounts = []
    for x in fwht(list(values)):
        q, r = divmod(x, len(values))
        if r or q < 0:
            raise ArithmeticError("invalid unsigned label weights")
        amounts.append(q)
    return amounts


class Cell:
    def __init__(self, graph, part, private, common):
        self.graph = graph
        self.part = part
        self.priv, self.wanted, self.rank = private
        self.shared, _, self.width = common
        self.inside = keys(graph.subgraph(part.inside))
        self.twists = [dict() for _ in range(1 << self.width)]
        for s in EVEN:
            live, wanted = self.residual(s)
            plane = PlaneSum(graph.subgraph(live))
            for z, table in enumerate(self.twists):
                total = 0
                for u in range(1 << self.rank):
                    entries = {e: sign(self.shared[e], z)*sign(self.priv[e], u) for e in self.inside}
                    total += sign(wanted, u) * plane.value(entries)
                q, r = divmod(total, 1 << self.rank)
                if r:
                    raise ArithmeticError("nonintegral private weight")
                table[s] = q
        if any(defect(table) for table in self.twists):
            raise ValueError("four-terminal identity failed")

    def residual(self, s):
        p = self.part
        live = p.inside - {v for i, v in enumerate(p.boundary) if s >> i & 1}
        wanted = self.wanted ^ reduce(xor, (self.priv[e] for i, e in enumerate(p.joints) if s >> i & 1), 0)
        return live, wanted

    def unrank(self, s, label, index, ways):
        live, rhs = self.residual(s)
        marks = {e: self.priv[e] | (self.shared[e] << self.rank) for e in self.inside}
        target = rhs | (label << self.rank)
        plane = SignedPlane(self.graph.subgraph(live), marks, target, self.rank+self.width)
        if plane.count(live, target) != ways:
            raise ArithmeticError("inconsistent terminal conditional")
        return plane.unrank(index)


class Exterior:
    def __init__(self, graph, parts, private, common):
        self.graph = graph
        self.labels, self.target, self.width = common
        self.price = self.width + max(p for _, _, p in private)
        self.cells = [Cell(graph, part, local, common) for part, local in zip(parts, private, strict=True)]
        exposed = set(graph) - set().union(*(p.inside for p in parts))
        self.outside = nx.Graph()
        self.outside.add_nodes_from(exposed)
        stubs = {(v, e): p.start+i for p in parts
                 for i, (v, e) in enumerate(zip(p.boundary, p.joints, strict=True))}
        covered = set().union(*(set(c.inside) for c in self.cells))
        self.mapping = {}
        for v, w in keys(graph):
            e = v, w
            if e not in covered:
                self.mapping[e] = edge(stubs.get((v, e), v), stubs.get((w, e), w))
        self.outside.add_edges_from(self.mapping.values())
        self.plans = []
        for z in range(1 << self.width):
            network = self.outside.copy()
            entries = {t: sign(self.labels[e], z) for e, t in self.mapping.items()}
            scale = 1
            for c in self.cells:
                local = untwist(network, entries, c.part.start, c.twists[z])
                if local is None:
                    break
                scale *= local
            else:
                self.plans.append((sign(z, self.target), scale, PlaneSum(network), entries))
        self.count = self.restricted(set(), set())

    def restricted(self, active, inactive):
        yes = {self.mapping[e] for e in active}
        no = {self.mapping[e] for e in inactive}
        touched = {v for e in yes for v in e}
        if len(touched) != 2*len(yes) or yes & no:
            return 0
        total = 0
        for coeff, scale, plane, entries in self.plans:
            weights = {e: x if e in yes or (e not in no and touched.isdisjoint(e)) else 0
                       for e, x in entries.items()}
            term, r = divmod(plane.value(weights), scale)
            if r:
                raise ArithmeticError("invalid common scale on the pinned exterior")
            total += coeff*term
        count, r = divmod(total, 1 << self.width)
        if r or count < 0:
            raise ArithmeticError("invalid conditional mass")
        return count

    def conditional(self, selected):
        """Given all exterior bits, convolve the signed internal labels of the fixed states."""
        target = self.target ^ reduce(xor, (self.labels[e] for e in selected), 0)
        states = [sum(1 << j for j, e in enumerate(c.part.joints) if e in selected) for c in self.cells]
        if any(s not in EVEN for s in states):
            raise ValueError("odd boundary on an even cell")
        cumulative = [1]*(1 << self.width)
        right = [inverse(cumulative)]
        local = []
        for c, s in reversed(list(zip(self.cells, states, strict=True))):
            values = [t[s] for t in c.twists]
            local.append(inverse(values))
            cumulative = [x*y for x, y in zip(cumulative, values, strict=True)]
            right.append(inverse(cumulative))
        return states, target, local[::-1], right[::-1]

    def unrank(self, index):
        if not 0 <= index < self.count:
            raise IndexError("four-port index out of bounds")
        selected, disabled = set(), set()
        mass = self.count
        for e in self.mapping:
            low = self.restricted(selected, disabled | {e})
            if not 0 <= low <= mass:
                raise ArithmeticError("invalid next exterior branch")
            if index < low:
                disabled.add(e)
                mass = low
            else:
                selected.add(e)
                mass -= low
                index -= low
        mate = {v: w for a, b in selected for v, w in ((a, b), (b, a))}
        states, need, local, right = self.conditional(selected)
        if right[0][need] != mass:
            raise ArithmeticError("boundary and interior weights differ")
        for i, c in enumerate(self.cells):
            for label, ways in enumerate(local[i]):
                other = right[i+1][need ^ label]
                if index < ways*other:
                    j, index = divmod(index, other)
                    mate.update(c.unrank(states[i], label, j, ways))
                    need ^= label
                    break
                index -= ways*other
            else:
                raise ArithmeticError("inconsistent shared-label choices")
        if index or need or len(mate) != len(self.graph):
            raise ArithmeticError("incomplete matching restoration")
        return mate


def locate(graph, labels, target, rank, limit):
    plans = []
    for size, parts in detected(graph):
        private, common = support_coordinates(graph, parts, labels, target, rank)
        # Unmeasured square pairs at the perimeter can have the same order.
        keep = [(p, row) for p, row in zip(parts, private, strict=True) if row[2]]
        if not keep:
            continue
        parts, private = zip(*keep, strict=True)
        price = common[2]+max(p for _, _, p in private)
        if price <= limit:
            plans.append(((price, -len(parts), size), parts, private, common))
    for _, parts, private, common in sorted(plans, key=lambda x: x[0]):
        try:
            return Exterior(graph, parts, private, common)
        except ValueError as exc:
            if "four-terminal identity" not in str(exc) and "nonplanar" not in str(exc):
                raise
    raise ValueError("no recognized four-edge layer with passing signed tables")


class FourShore(JoinedShore):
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
            raise ValueError("expected a nonnegative cost limit")
        self.join = locate(self.graph, labels, target, self.rank, limit)
        if not self.join.count:
            raise EmptyShore("no consistent four-edge layer matching")


class FourReference(PlaneMatchingReference):
    def __init__(self, reader, pins, observations, *, weight=None, limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        self.shore_type = partial(FourShore, limit=limit)
        ReceivedMatchingReference.__init__(self, reader, pins, self.observations, weight=weight)
        self.g = sum(s.mass() for s in self.shores)


def four_matching_pair(printed, pins, observations, query, rng, *, limit=None):
    model = FourReference(NumberedCyclicSAT(printed), pins, observations, limit=limit)
    if model.fiber.logical_count * model.law.q > model.g:
        raise ValueError("registered two-trial test failed")
    return model.draw_pair(query, rng)
