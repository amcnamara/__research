"""Cold native counting from ordered face packets with literal rank-one separators."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from random import SystemRandom

import networkx as nx

from counted_boundaries_on_a_private_clause_cycle import BITS, IDENTITY, CyclePacket, loss, matrix_product
from perfect_fano_winding import exact_choice
from planar_cold_clause_partition import COLD, characters, draw_tree_word
from planar_face_spin_weights import (
    difference_values, fourier, optimal_face_orders, pfaffian_defect, planar_spin_mass,
    reorder_spin_values, repair_face, spin_values,
)


@dataclass(frozen=True)
class FaceGroup:
    path: tuple
    links: tuple
    reset: CyclePacket


class LiteralPacket:
    def __init__(self, packet, activity):
        self.packet = packet
        self.words = tuple(product(BITS, repeat=len(packet.helpers)))
        self.weights = {}
        matrices = {}
        for boundary in product(BITS, repeat=len(packet.edge)):
            old = dict(zip(packet.edge, boundary))
            entries = []
            for left, right in product(BITS, repeat=2):
                old.update({packet.left: left, packet.right: right})
                weights = tuple(activity ** loss(packet.rows, old | dict(zip(packet.helpers, z)))
                                for z in self.words)
                self.weights[boundary, left, right] = weights
                entries.append(sum(weights))
            matrices[boundary] = tuple(entries)
        if packet.edge:
            if matrices[0, 0] != matrices[1, 1] or matrices[0, 1] != matrices[1, 0]:
                raise ValueError("a summed packet depends on the orientation of its retained edge")
            self.matrices = (matrices[0, 0], matrices[0, 1])
        else:
            self.matrices = (matrices[()],)


class OrderedFaceLaw:
    """The supplied core is connected after ignoring its free variables."""

    def _load_source(self, core_rows, packets, eighth_root, core_variables):
        root = F(eighth_root)
        if root <= 0:
            raise ValueError("a positive rational eighth root of the activity is required")
        self.activity = root ** 8
        self.core_rows = tuple(core_rows)
        if not packets:
            raise ValueError("one or more literal packets are required")
        self.clauses = self.core_rows + tuple(row for p in packets for row in p.rows)
        if any(len(row) != 3 or len(set(map(abs, row))) != 3 or any(type(v) is not int or not v for v in row)
               for row in self.clauses):
            raise ValueError("all original rows must be proper signed ternary clauses")
        self.variables, terms = characters(self.core_rows, core_variables)
        self.scalar = root ** terms.pop((), 0)
        if any(len(s) > 2 for s in terms):
            raise ValueError("the full core must have only pair and field characters")
        pairs = {(0, *s) if len(s) == 1 else s: j for s, j in terms.items() if j}
        self.edges = tuple(sorted(pairs))
        self.fields = [(root ** pairs[e], root ** -pairs[e]) for e in self.edges]
        graph = nx.Graph(self.edges)
        if not graph or not nx.is_connected(graph):
            raise ValueError("the nonconstant retained core must be a connected pair graph")
        self.has_anchor = 0 in graph
        self.spin_names = ((0,) if self.has_anchor else ()) + self.variables
        index = {e: i for i, e in enumerate(self.edges)}
        self.tree = [(a, b, index[tuple(sorted((a, b)))]) for a, b in nx.bfs_edges(graph, min(graph))]
        self.free = tuple(v for v in self.variables if v not in graph)
        private = [p.left for p in packets] + [v for p in packets for v in p.helpers]
        if len(private) != len(set(private)) or set(private).intersection(self.variables) or any(
                type(v) is not int or v <= 0 for v in private):
            raise ValueError("the private state and helper names must be distinct and off the core")
        if any(p.right != packets[(j+1) % len(packets)].left for j, p in enumerate(packets)):
            raise ValueError("the private state links must form the supplied closed cycle")
        for p in packets:
            allowed = {*p.edge, p.left, p.right, *p.helpers}
            if any(abs(v) not in allowed for row in p.rows for v in row):
                raise ValueError("a packet uses a variable outside its terminals and helpers")
        self.word_size = len(self.variables) + len(private)
        marks = [tuple(sorted(p.edge)) for p in packets if p.edge]
        if len(set(marks)) != len(marks) or any(edge not in pairs for edge in marks):
            raise ValueError("each marked packet needs a distinct original retained pair")
        self.sequence = [LiteralPacket(p, self.activity) for p in packets]

    def __init__(self, core_rows, groups, *, eighth_root=F(1, 1 << 32), allow_repair=False,
                 core_variables=None, optimize_embedding=False):
        groups = tuple(groups)
        if not groups:
            raise ValueError("one or more ordered face groups are required")
        packets = tuple(p for g in groups for p in (g.reset, *g.links))
        self._load_source(core_rows, packets, eighth_root, core_variables)
        by_left = {link.packet.left: link for link in self.sequence}
        segments = []
        ends = []
        for g in groups:
            if g.reset.edge or len(g.links) not in (2, 3) or len(g.path) != len(g.links)+1 or len(
                    set(g.path)) != len(g.path):
                raise ValueError("supply an unmarked reset and a two- or three-edge simple face path")
            reset = by_left[g.reset.left]
            r = reset.matrices[0]
            if r[0] * r[3] != r[1] * r[2]:
                raise ValueError("the literal separator transfer must have rank one")
            ends.append(((r[0], r[2]), (F(1), F(r[1], r[0]))))
            links = []
            for p, a, b in zip(g.links, g.path, g.path[1:]):
                edge = tuple(sorted((a, b)))
                if tuple(sorted(p.edge)) != edge:
                    raise ValueError("the ordered path must mark distinct original retained edges")
                links.append(by_left[p.left])
            segments.append(links)

        self.face_factors = []
        self.face_values = []
        self.defects = []
        self.distortion = F(1)
        self.optimal_distortion_fourth = F(1)
        native_factors = []
        for j, (g, links) in enumerate(zip(groups, segments)):
            left = ends[j][1]
            right = ends[(j+1) % len(groups)][0]
            values = []
            for diffs in range(1 << len(links)):
                m = IDENTITY
                for i, link in enumerate(links):
                    m = matrix_product(m, link.matrices[(diffs >> i) & 1])
                values.append(sum(left[a] * m[2*a+b] * right[b] for a, b in product(BITS, repeat=2)))
            self.face_values.append(tuple(values))
            native_factors.append((g.path, spin_values(values, len(g.path))))

        # The literal path fixes each tensor. Geometry chooses only the order
        # of its named terminals around the disk used for contraction.
        if optimize_embedding:
            orders, _ = optimal_face_orders(self.edges, native_factors)
        else:
            orders = [scope for scope, _ in native_factors]
        for (scope, table), order in zip(native_factors, orders):
            if order != scope:
                table = reorder_spin_values(scope, table, order)
            defect = pfaffian_defect(fourier(table))
            self.defects.append(defect)
            if defect:
                if not allow_repair:
                    raise ValueError("the true ordered four-terminal table fails the Pfaffian identity")
                fitted, error, optimal = repair_face(difference_values(table), 16 + len(groups).bit_length())
                table = spin_values(fitted, 4)
                self.distortion *= error
                self.optimal_distortion_fourth *= optimal
            self.face_factors.append((order, table))

    def partition(self, pins=None):
        """Return the contracted mass and honor every retained edge-difference pin."""
        return self._spin_partition(self.spin_names, self.face_factors, pins)

    def _spin_partition(self, spin_names, local_factors, pins, fields=None):
        pins = dict(pins or {})
        if any(i not in range(len(self.edges)) or b not in BITS for i, b in pins.items()):
            raise ValueError("invalid retained edge-difference pin")
        factors = list(local_factors)
        for i, (e, pair) in enumerate(zip(self.edges, self.fields if fields is None else fields)):
            if i in pins:
                pair = tuple(v if b == pins[i] else 0 for b, v in enumerate(pair))
            factors.append((e, spin_values(pair, 2)))
        return self.scalar * planar_spin_mass(spin_names, factors) / (2 if self.has_anchor else 1)

    def bounds(self, pins=None):
        center = self.partition(pins)
        return center / self.distortion, center * self.distortion

    def cold_decision(self):
        """Decide the supplied zero-versus-m/16 native promise using its 6m-bit budget."""
        m = len(self.clauses)
        if self.activity != COLD or self.word_size > 3*m or self.distortion > 1 << (6*m):
            raise ValueError("the supplied instance has no certified cold decision at this budget")
        return self.partition() ** 2 > F(1, 1 << (13*m))

    def draw(self, rng=None, *, pins=None):
        """Draw the contracted core and restore the exact named private conditional."""
        rng = SystemRandom() if rng is None else rng
        word = draw_tree_word(self.tree, self.free, {}, self.partition, rng, pins)
        boundaries = [tuple(word[v] for v in link.packet.edge) for link in self.sequence]
        suffix = [IDENTITY]
        for link, bits in reversed(list(zip(self.sequence, boundaries))):
            matrix = link.matrices[sum(bits) % 2]
            suffix.append(matrix_product(matrix, suffix[-1]))
        suffix.reverse()
        start = state = exact_choice(BITS, (suffix[0][0], suffix[0][3]), rng)
        for j, (link, bits) in enumerate(zip(self.sequence, boundaries)):
            packet = link.packet
            options = [(b, z) for b in BITS for z in range(len(link.words))]
            weights = [link.weights[bits, state, b][z] * suffix[j+1][2*b+start] for b, z in options]
            word[packet.left] = state
            state, z = exact_choice(options, weights, rng)
            word.update(zip(packet.helpers, link.words[z]))
        assert state == start
        return word
