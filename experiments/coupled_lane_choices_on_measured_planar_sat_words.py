"""Recover independent measured exterior changes and minimize their actual binary bank price."""

from collections import Counter

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def _dependencies(columns, flips):
    _, relations = fundamental(columns)
    moves = []
    used = 0
    for relation in relations:
        change = 0
        for i in indices(relation):
            change ^= flips[i]
        if not change or change & used:
            return None
        moves.append(change)
        used |= change
    return tuple(moves)


def component_moves(repair):
    """First try the full exterior fiber. Then restrict to the canonical spins and active lanes."""
    ref = repair.reference
    free = list(indices(((1 << ref.sites) - 1) ^ ref.pinned))
    moves = _dependencies([repair.columns[v] for v in free], [1 << v for v in free])
    if moves is not None:
        return moves, True
    columns, flips = [], []
    for v in repair.directions:
        partner = repair.special[repair.where[v]]
        column = repair.columns[v] ^ repair.columns[partner]
        if column:
            columns.append(column)
            flips.append((1 << v) ^ (1 << partner))
    moves = _dependencies(columns, flips)
    if moves is None:
        raise ValueError("the received affine changes do not have disjoint supports")
    return moves, False


def star_requirements(ends, base, phase):
    """Return the requirements for each pair that can actually be false."""
    banks = ([], [])
    for slot, pair in enumerate(zip(*ends, strict=True)):
        wanted = {}
        for v, sign in pair:
            variable = phase.get(v)
            # Equality of the base bit and the sign means the literal is initially true.
            at_true = int(((base >> v) & 1) == sign)
            if variable is None:
                if at_true:
                    break
            elif wanted.setdefault(variable, at_true) != at_true:
                break
        else:
            banks[slot // 15].append(tuple(wanted.items()))
    # The minimum can ignore a whole bank even when many unrelated phases touch it.
    if len(banks[0]) <= banks[1].count(()):
        banks = (banks[0],)
    elif len(banks[1]) <= banks[0].count(()):
        banks = (banks[1],)
    return banks


def _star_terms(ends, base, phase, max_arity=2):
    banks = star_requirements(ends, base, phase)
    active = {v for bank in banks for pair in bank for v, _ in pair}
    if len(active) > max_arity:
        limit = {2: "two", 3: "three"}.get(max_arity, str(max_arity))
        raise ValueError(f"a live star uses more than {limit} measured components")
    variables = tuple(sorted(active))
    table = []
    for index in range(1 << len(variables)):
        bits = {v: (index >> j) & 1 for j, v in enumerate(variables)}
        table.append(min(sum(all(bits[v] == value for v, value in pair) for pair in bank)
                         for bank in banks))
    return variables, table


def submodular_network(linear, couplings, start, finish):
    """Represent twice a binary submodular quadratic, up to a constant."""
    fields = {i: 2*h for i, h in linear.items()}
    network = nx.DiGraph()
    network.add_nodes_from((*fields, start, finish))
    for (i, j), weight in couplings.items():
        if weight > 0:
            raise ValueError("the signed pair prices cannot all be made submodular")
        fields[i] += weight
        fields[j] += weight
        network.add_edge(i, j, capacity=-weight)
        network.add_edge(j, i, capacity=-weight)
    for i, field in fields.items():
        if field > 0:
            network.add_edge(start, i, capacity=field)
        elif field < 0:
            network.add_edge(i, finish, capacity=-field)
    return network


class MeasuredBankCut:
    _coordinate_moves = staticmethod(component_moves)

    def __init__(self, repair):
        self.repair = repair
        self.base = repair.repair().word
        self.moves, self.full = self._coordinate_moves(repair)
        self._read_prices()

    def local_tables(self, max_arity):
        phase = {v: i for i, move in enumerate(self.moves) for v in indices(move)}
        for _, _, ends, weight in self.repair.prices.tables:
            variables, table = _star_terms(ends, self.base, phase, max_arity)
            yield variables, table, weight

    def _read_prices(self):
        self.constant = 0
        self.unaries = [0] * len(self.moves)
        self.interactions = Counter()
        for variables, table, weight in self.local_tables(2):
            self.constant += weight * table[0]
            for j, v in enumerate(variables):
                self.unaries[v] += weight * (table[1 << j] - table[0])
            if len(variables) == 2:
                self.interactions[variables] += weight * (table[3] - table[2] - table[1] + table[0])
        self.interactions = {edge: value for edge, value in self.interactions.items() if value}

    def cost(self, mask):
        return (self.constant + sum(self.unaries[i] for i in indices(mask))
                + sum(w for (i, j), w in self.interactions.items() if mask >> i & mask >> j & 1))

    def exterior(self, mask):
        word = self.base
        for i in indices(mask):
            word ^= self.moves[i]
        return word

    def cut_network(self):
        """Return the equivalent nonnegative capacities and the switches on the phase bits."""
        n = len(self.moves)
        edges = nx.Graph()
        edges.add_nodes_from(range(n))
        for (i, j), weight in self.interactions.items():
            edges.add_edge(i, j, reverse=int(weight > 0))
        gauge = {}
        for i in range(n):
            if i in gauge:
                continue
            gauge[i] = 0
            for a, b in nx.bfs_edges(edges, i):
                gauge[b] = gauge[a] ^ edges[a][b]["reverse"]

        fields = {i: h*(1-2*gauge[i]) for i, h in enumerate(self.unaries)}
        couplings = {}
        for (i, j), weight in self.interactions.items():
            a, b = 1 - 2*gauge[i], 1 - 2*gauge[j]
            couplings[i, j] = weight*a*b
            fields[i] += weight*a*gauge[j]
            fields[j] += weight*b*gauge[i]
        return submodular_network(fields, couplings, n, n+1), gauge

    def best_mask(self):
        network, gauge = self.cut_network()
        n = len(self.moves)
        _, (_, far) = nx.minimum_cut(network, n, n + 1)
        return sum((gauge[i] ^ int(i in far)) << i for i in range(n))

    def complete(self):
        mask = self.best_mask()
        cost, word = self.repair.reader.native.complete(self.exterior(mask))
        if cost != self.cost(mask):
            raise ArithmeticError("the measured binary price did not lift to the original clauses")
        return cost, word


def received_measured_word(printed, pins, observations):
    reader = NumberedCyclicSAT(printed)
    cut = MeasuredBankCut(MeasuredNativeRepair(reader, pins, observations))
    return cut.complete()
