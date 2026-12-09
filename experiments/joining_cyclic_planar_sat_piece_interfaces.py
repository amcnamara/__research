"""Count and draw ordinary buffered SAT words at the actual ports of a two-edge-cut cactus."""

from itertools import product

import networkx as nx

from contracting_clean_phases_in_buffered_planar_sat import fill_order, packed_bits
from joining_planar_sat_ground_counts_at_received_cuts import (
    BoundaryPiece, JoinedReference, JoinedSpinLaw, NumberedJoinedSAT, PieceContacts,
    draw_index, minimizing_weights,
)


class CutClass:
    """A cut class can have several induced components, each with its own field orientation."""

    def __init__(self, law, nodes, internal, ports):
        support = nx.Graph()
        support.add_nodes_from(nodes)
        support.add_edges_from(law.ends[i] for i in internal)
        self.nodes = nodes
        self.port_index = {v: i for i, v in enumerate(sorted(ports))}
        self.components = []
        self.positions = []
        for vertices in sorted(map(sorted, nx.connected_components(support))):
            component_ports = ports.intersection(vertices)
            members = set(vertices)
            edges = [i for i in internal if law.ends[i][0] in members]
            self.components.append(BoundaryPiece(law, tuple(vertices), edges, component_ports))
            self.positions.append(tuple(self.port_index[v] for v in sorted(component_ports)))
        self.price = len(ports) + max(p.uncut + p.errors for p in self.components)

    def prepare(self):
        for component in self.components:
            component.prepare()
        self.values = []
        for state in range(1 << len(self.port_index)):
            energy, count = 0, 1
            for component, positions in zip(self.components, self.positions, strict=True):
                floor, ways = component.values[packed_bits(state, positions)]
                energy += floor
                count *= ways
            self.values.append((energy, count))

    def draw_original(self, state, rng):
        return sum(p.draw_original(packed_bits(state, pos), rng)
                   for p, pos in zip(self.components, self.positions, strict=True))


class PieceCactus(PieceContacts):
    def __init__(self, law, name, partition):
        super().__init__(law, name, partition)
        self.order, self.width = fill_order(self.tree)
        if self.width > 2:
            raise ValueError("the received cut classes do not admit the required width-two order")
        self.pieces = [CutClass(law, nodes, inner, ports)
                       for nodes, inner, ports in zip(partition, self.internal, self.ports, strict=True)]

    def prepare(self):
        factors = []
        for i, piece in enumerate(self.pieces):
            piece.prepare()
            factors.append(((i,), {(x,): value for x, value in enumerate(piece.values)}))
        sizes = [range(len(piece.values)) for piece in self.pieces]
        for a, b in self.tree.edges():
            table = {(x, y): self.seam_price(a, b, x, y) for x, y in product(sizes[a], sizes[b])}
            factors.append(((a, b), table))
        self.steps = []
        for site in self.order:
            touching = [(scope, table) for scope, table in factors if site in scope]
            factors = [(scope, table) for scope, table in factors if site not in scope]
            neighbors = tuple(sorted({i for scope, _ in touching for i in scope if i != site}))
            if len(neighbors) > self.width:
                raise ArithmeticError("factor support exceeds the verified order")
            bag = (site, *neighbors)
            inputs = [(tuple(bag.index(i) for i in scope), table) for scope, table in touching]
            reduced, choices = {}, {}
            for boundary in product(*(sizes[i] for i in neighbors)):
                totals = []
                for value in sizes[site]:
                    state = (value, *boundary)
                    energy, count = 0, 1
                    for positions, table in inputs:
                        floor, ways = table[tuple(state[i] for i in positions)]
                        energy += floor
                        count *= ways
                    totals.append((energy, count))
                floor, weights = minimizing_weights(totals)
                choices[boundary] = weights
                reduced[boundary] = floor, sum(weights)
            factors.append((neighbors, reduced))
            self.steps.append((site, neighbors, choices))
        (scope, result), = factors
        if scope:
            raise ArithmeticError("the contact elimination left an unresolved port")
        self.floor, self.count = result[()]

    def draw_old(self, rng):
        states = {}
        for site, neighbors, choices in reversed(self.steps):
            boundary = tuple(states[i] for i in neighbors)
            states[site] = draw_index(choices[boundary], rng)
        return sum(piece.draw_original(states[i], rng) for i, piece in enumerate(self.pieces))


class CyclicSpinLaw(JoinedSpinLaw):
    def _join_partition(self, name, partition):
        if name == "two-edge cuts":
            return PieceCactus(self, name, partition)
        return super()._join_partition(name, partition)


class CyclicReference(JoinedReference):
    spin_law = CyclicSpinLaw


class NumberedCyclicSAT(NumberedJoinedSAT):
    reference = CyclicReference
