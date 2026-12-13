"""Sample measured named SAT prisms whose ornament features satisfy signed unary or binary parities."""

from collections import defaultdict
from math import prod

import networkx as nx

from conditioned_cyclic_planar_sat_spin_words import ConditionalCyclicReference, edge_options
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_sat_ground_counts_at_received_cuts import draw_index


TWIN_PAIRS = {(3, 4), (8, 9)}
ROOT_PAIR = (2, 7)


def _feature_rows(columns, height):
    """Transpose sparse bit columns without changing the order of any row.

    Consecutive zero equations still test their own target bits. Each
    occurrence of a duplicated column occupies a distinct feature bit.
    """
    if (height>=128 and all(c>=0 for c in columns)
            and 8*sum(c.bit_count() for c in columns)<=height*len(columns)):
        pending = {}
        for j,c in enumerate(columns):
            while c:
                low = c & -c
                i = low.bit_length()-1
                pending[i] = pending.get(i,0) | (1<<j)
                c ^= low
        for i in range(height):
            yield pending.pop(i,0)
    else:
        for i in range(height):
            yield sum(((column >> i) & 1) << j for j, column in enumerate(columns))


def feature_expressions(columns, target):
    """Eliminate the constraints and write each feature as an affine bit mask."""
    rows = {}
    height = max([target.bit_length(), *(column.bit_length() for column in columns)])
    for i,row in enumerate(_feature_rows(columns,height)):
        rhs = (target >> i) & 1
        while row:
            at = row.bit_length() - 1
            if at not in rows:
                rows[at] = row, rhs
                break
            previous, bit = rows[at]
            row, rhs = row ^ previous, rhs ^ bit
        else:
            if rhs:
                raise ValueError("inconsistent feature parities")

    # Bit zero stores the constant. Every nonpivot feature is an independent coordinate.
    expressions = []
    for j in range(len(columns)):
        if j in rows:
            mask, value = rows[j]
            mask ^= 1 << j
            while mask:
                bit = mask & -mask
                value ^= expressions[bit.bit_length() - 1]
                mask ^= bit
        else:
            value = 1 << (j + 1)
        expressions.append(value)
    return expressions


def signed_components(columns, target):
    """Recover y_j = offset_j XOR its free component bit from the full affine row space."""
    groups = defaultdict(list)
    for j, value in enumerate(feature_expressions(columns, target)):
        component = value >> 1
        if component.bit_count() > 1:
            raise ValueError("the feature space requires an equation of arity at least three")
        groups[component].append((j, value & 1))
    return tuple((bool(component), tuple(entries)) for component, entries in groups.items())


class BinaryFeatureMinima:
    """Count and sample minimum words by their old shore and independent signed feature components."""

    def __init__(self, law, columns, target):
        graph = nx.MultiGraph()
        graph.add_nodes_from(range(law.n))
        graph.add_edges_from(law.ends)
        if (law.field or any(columns[:law.n]) or not nx.is_connected(graph)
                or any(d != 3 for _, d in graph.degree()) or not nx.is_bipartite(graph)):
            raise ValueError("expected a connected cubic bipartite zero-field source with interior observations")
        if len(columns) != law.n + 12 * len(law.ends):
            raise ValueError("one syndrome column is required per logical site")
        color = nx.bipartite.color(graph)
        self.law, self.target = law, target
        self.shores = tuple(sum(1 << v for v in graph if color[v] == phase) for phase in (0, 1))
        pairs, syndromes, marked = [], [], []
        for j in range(len(law.ends)):
            start = law.n + 12*j
            local = columns[start:start+12]
            pair = tuple(i for i, column in enumerate(local) if column)
            if pair:
                if pair not in TWIN_PAIRS and pair != ROOT_PAIR:
                    raise ValueError("unsupported measurements within one ornamented edge")
                if local[pair[0]] != local[pair[1]]:
                    raise ValueError("the two sites do not enter through their parity")
                syndromes.append(local[pair[0]])
                marked.append(j)
            pairs.append(pair)

        self.groups = []
        excess = 0
        for free, entries in signed_components(syndromes, target):
            edges = tuple((marked[j], offset) for j, offset in entries)
            phases = (0, 1) if free else (0,)
            prices = [sum(phase ^ offset for j, offset in edges if pairs[j] in TWIN_PAIRS)
                      for phase in phases]
            minimum = min(prices)
            excess += minimum
            self.groups.append((edges, tuple(phase for phase, price in zip(phases, prices) if price == minimum)))
        self.floor = -5*len(law.ends) - law.n//2 + excess
        self.tables, self.phase_weights, self.shore_weights = [], [], []
        for shore in self.shores:
            tables = []
            for (u, v), pair in zip(law.ends, pairs, strict=True):
                marker = tuple(int(i in pair) for i in range(12))
                _, fills = edge_options(0, (shore >> u) & 1, (shore >> v) & 1, marker)
                tables.append(fills)
            mass = prod(len(table[0]) for table, pair in zip(tables, pairs, strict=True) if not pair)
            weights = []
            for edges, phases in self.groups:
                options = tuple(prod(len(tables[j][phase ^ offset]) for j, offset in edges) for phase in phases)
                weights.append(options)
                mass *= sum(options)
            self.tables.append(tables)
            self.phase_weights.append(weights)
            self.shore_weights.append(mass)

    def measure(self):
        return {self.target: (self.floor, sum(self.shore_weights))}

    def ground_word(self, target, floor, count, rng):
        if self.measure().get(target) != (floor, count):
            raise ValueError("incorrect binary-feature ground request")
        s = draw_index(self.shore_weights, rng)
        values = [0] * len(self.law.ends)
        for (edges, phases), weights in zip(self.groups, self.phase_weights[s], strict=True):
            phase = phases[draw_index(weights, rng)]
            for j, offset in edges:
                values[j] = phase ^ offset
        word = self.shores[s]
        for j, (table, bit) in enumerate(zip(self.tables[s], values, strict=True)):
            word |= rng.choice(table[bit]) << (self.law.n + 12*j)
        return word


class BinaryFeatureReference(ConditionalCyclicReference):
    def make_minima(self):
        return BinaryFeatureMinima(self.law, self.fiber.columns, self.fiber.target)


def draw_numbered_binary_features(printed, pins, observations, rng):
    reader = NumberedCyclicSAT(printed)
    conditioned = BinaryFeatureReference(reader, pins, observations)
    return reader.native.complete(conditioned.draw(rng))
