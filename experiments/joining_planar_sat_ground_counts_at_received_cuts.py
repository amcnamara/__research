"""Join boundary-conditioned counts and use one thermal correction on the received SAT source."""

from collections import Counter, defaultdict

import networkx as nx

from check_original_vertices_after_uniform_planar_sat_buffer_sampling import edge_minima
from contracting_clean_phases_in_buffered_planar_sat import GroundChart, plane_edge_classes, quotient_labels
from ordinary_sat_words_near_a_maximum_planar_cut import (
    EndpointSection, NearCutReference, NearCutSpinLaw, NumberedNearCutSAT, phase_pins, weighted_plane_cut,
)


def cut_partitions(graph):
    """Only the original incidence graph is supplied. A grouping must still pass the contact-tree test."""
    weights = Counter(tuple(sorted(edge)) for edge in graph.edges())
    simple = nx.Graph()
    simple.add_nodes_from(graph)
    simple.add_weighted_edges_from(((u, v, w) for (u, v), w in weights.items()), weight="capacity")
    yield "whole", (tuple(sorted(graph)),)
    without_bridges = simple.copy()
    without_bridges.remove_edges_from(nx.bridges(simple))
    yield "bridges", tuple(sorted(tuple(sorted(c)) for c in nx.connected_components(without_bridges)))
    cut_tree = nx.gomory_hu_tree(simple, capacity="capacity")
    cut_tree.remove_edges_from([(u, v) for u, v, d in cut_tree.edges(data=True) if d["weight"] <= 2])
    yield "two-edge cuts", tuple(sorted(tuple(sorted(c)) for c in nx.connected_components(cut_tree)))


def minimizing_weights(values):
    floor = min(e for e, _ in values)
    return floor, tuple(count if e == floor else 0 for e, count in values)


def draw_index(weights, rng):
    ticket = rng.randrange(sum(weights))
    for i, weight in enumerate(weights):
        if ticket < weight:
            return i
        ticket -= weight
    raise ArithmeticError("inconsistent integer weights")


class BoundaryPiece:
    def __init__(self, law, nodes, internal, ports):
        self.nodes = nodes
        where = {v: i for i, v in enumerate(nodes)}
        self.n = len(nodes)
        self.ends = [(where[law.ends[i][0]], where[law.ends[i][1]]) for i in internal]
        graph = nx.MultiGraph()
        graph.add_nodes_from(range(self.n))
        graph.add_edges_from(self.ends)
        self.shore, bad, self.uncut, self.good = weighted_plane_cut(graph)
        self.ports = tuple(where[v] for v in sorted(ports))
        self.port_index = {v: i for i, v in enumerate(sorted(ports))}
        self.mask = sum(1 << v for v in self.ports)
        self.dangling = {v: 3 - graph.degree(v) for v in self.ports}
        self.half_edges = sum(self.dangling.values())
        if self.half_edges != 3 * self.n - 2 * len(self.ends):
            raise ValueError("the boundary omits a cut endpoint")

        self.size = self.n + 12 * len(internal)
        field = sum(((law.field >> v) & 1) << i for i, v in enumerate(nodes))
        for i, original in enumerate(internal):
            field |= ((law.field >> (law.n + 12 * original)) & 4095) << (self.n + 12 * i)
        self.flipped = 2 * field.bit_count() > self.size
        self.constant = 0
        if self.flipped:
            self.constant = 2 * self.size - self.half_edges - 4 * field.bit_count()
            field ^= (1 << self.size) - 1
        self.field = field
        self.errors = field.bit_count()
        self.local = [edge_minima((field >> (self.n + 12 * i)) & 4095) for i in range(len(internal))]
        self.price = len(self.ports) + self.uncut + self.errors
        self.sections = []
        self.values = []

    def prepare(self):
        old_mask = (1 << self.n) - 1
        old_field = self.field & old_mask
        clean = edge_minima(0)
        lower = -4 * old_field.bit_count() + sum(
            min(cost - base for (cost, _), (base, _) in zip(table, clean, strict=True))
            for table in self.local
        )
        for state in range(1 << len(self.ports)):
            fixed = sum(((state >> i) & 1) << v for i, v in enumerate(self.ports))
            if self.flipped:
                fixed ^= self.mask
            bound = None
            for shore in (self.shore, old_mask ^ self.shore):
                for trial in (shore, shore | old_field):
                    word = (trial & ~self.mask) | fixed
                    deficit = 0
                    change = -4 * (word & old_field).bit_count()
                    for (u, v), table in zip(self.ends, self.local, strict=True):
                        index = 2 * ((word >> u) & 1) + ((word >> v) & 1)
                        deficit += int(index == 0) + 2 * int(index == 3)
                        change += table[index][0] - clean[index][0]
                    candidate = deficit + 3 * (change - lower)
                    bound = candidate if bound is None else min(bound, candidate)
            if not 0 <= bound <= 2 * self.uncut + 4 * len(self.ports) + 12 * self.errors:
                raise ArithmeticError("invalid conditional bound on equal internal edges")
            groups = plane_edge_classes(self.good, bound + 1)
            width = 18 * (bound + 1) + self.uncut
            candidates = []
            for group in groups:
                labels = quotient_labels(self.n, group)
                pins = phase_pins(labels, self.ports, fixed, self.shore)
                if pins is not None:
                    candidates.append((group, GroundChart(self, labels, width, phase_pins=pins)))
            floor = min(chart.floor for _, chart in candidates)
            groups, charts = zip(*((group, chart) for group, chart in candidates if chart.floor == floor))
            section = EndpointSection(fixed, floor, charts, groups, sum(c.count for c in charts), width)
            self.sections.append(section)
            shift = self.constant
            if self.flipped:
                shift += 2 * sum(d * ((fixed >> v) & 1) for v, d in self.dangling.items())
            self.values.append((floor + shift, section.ground_count(self, self.ports)))

    def draw_original(self, state, rng):
        section = self.sections[state]
        old = section.old_trial(self, rng)
        while old is None:
            old = section.old_trial(self, rng)
        if self.flipped:
            old ^= (1 << self.n) - 1
        return sum(((old >> i) & 1) << v for i, v in enumerate(self.nodes))


class PieceContacts:
    def __init__(self, law, name, partition):
        self.name = name
        self.tree = nx.Graph()
        self.tree.add_nodes_from(range(len(partition)))
        self.seams = defaultdict(list)
        where = {v: i for i, nodes in enumerate(partition) for v in nodes}
        inner = [[] for _ in partition]
        ports = [set() for _ in partition]
        for i, (u, v) in enumerate(law.ends):
            a, b = where[u], where[v]
            if a == b:
                inner[a].append(i)
            else:
                ports[a].add(u)
                ports[b].add(v)
                self.tree.add_edge(a, b)
                self.seams[min(a, b), max(a, b)].append((u, v, a, law.local[i]))
        self.pieces = []
        self.internal = inner
        self.ports = ports

    def seam_price(self, a, b, x, y):
        states = {a: x, b: y}
        energy, count = 0, 1
        for u, v, u_piece, table in self.seams[min(a, b), max(a, b)]:
            v_piece = b if u_piece == a else a
            left = (states[u_piece] >> self.pieces[u_piece].port_index[u]) & 1
            right = (states[v_piece] >> self.pieces[v_piece].port_index[v]) & 1
            cost, ways = table[2 * left + right]
            energy += cost
            count *= ways
        return energy, count


class PieceTree(PieceContacts):
    def __init__(self, law, name, partition):
        super().__init__(law, name, partition)
        if not nx.is_tree(self.tree):
            return
        for i, nodes in enumerate(partition):
            check = nx.Graph()
            check.add_nodes_from(nodes)
            check.add_edges_from(law.ends[j] for j in self.internal[i])
            if not nx.is_connected(check):
                self.pieces = []
                return
            self.pieces.append(BoundaryPiece(law, nodes, self.internal[i], self.ports[i]))

    def prepare(self):
        for piece in self.pieces:
            piece.prepare()
        self.children = list(nx.bfs_edges(self.tree, 0))
        self.backtrace = {}
        totals = [list(piece.values) for piece in self.pieces]
        for parent, child in reversed(self.children):
            choices = []
            for x, (base, multiplicity) in enumerate(totals[parent]):
                values = []
                for y, (child_floor, child_count) in enumerate(totals[child]):
                    edge_floor, edge_count = self.seam_price(parent, child, x, y)
                    values.append((child_floor + edge_floor, child_count * edge_count))
                floor, weights = minimizing_weights(values)
                totals[parent][x] = base + floor, multiplicity * sum(weights)
                choices.append(weights)
            self.backtrace[parent, child] = choices
        self.floor, self.root = minimizing_weights(totals[0])
        self.count = sum(self.root)

    def draw_old(self, rng):
        states = [0] * len(self.pieces)
        states[0] = draw_index(self.root, rng)
        for parent, child in self.children:
            weights = self.backtrace[parent, child][states[parent]]
            states[child] = draw_index(weights, rng)
        return sum(piece.draw_original(s, rng) for piece, s in zip(self.pieces, states, strict=True))


class JoinedSpinLaw(NearCutSpinLaw):
    def _join_partition(self, name, partition):
        return PieceTree(self, name, partition)

    def _prepare_ground(self, graph, shore, upper):
        self.shore = shore
        candidates = []
        seen = set()
        for name, partition in cut_partitions(graph):
            if partition in seen:
                continue
            seen.add(partition)
            tree = self._join_partition(name, partition)
            if tree.pieces:
                price = max(p.price for p in tree.pieces)
                candidates.append((price, tree))
        self.price, self.join = min(candidates, key=lambda candidate: candidate[0])
        self.join.prepare()
        self.floor = self.join.floor
        self.g = self._envelope = self.join.count
        if self.floor > upper:
            raise ArithmeticError("joined minimum exceeds a feasible global word")

    def try_ground(self, rng):
        return self._fill_interiors(self.join.draw_old(rng), rng)


class JoinedReference(NearCutReference):
    spin_law = JoinedSpinLaw


class NumberedJoinedSAT(NumberedNearCutSAT):
    reference = JoinedReference
