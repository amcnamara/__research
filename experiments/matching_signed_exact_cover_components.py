"""Contract overlapping signed exact-one rows parsimoniously before matching their phase choices."""

from collections import defaultdict
from itertools import combinations, product

import networkx as nx

from balanced_incidence_projective_packing import padded_packing_word, signed_incidence
from cographic_local_normals import maximum_matching
from projective_edge_bases_for_planar_packets import (
    physical_activity_products, planar_table_score, plane_matching_sum, signed_padded_score,
)
from signed_degree_factor_prediction import UnsupportedPackets, degree_factor, packet_graph


def first_overlap(resolved):
    shared = {}
    for i, row in enumerate(resolved):
        cols = sorted({v for v, _ in row if v})
        if len(cols) < 3:
            return (i,)
        for pair in combinations(cols, 2):
            if pair in shared:
                return shared[pair], i
            shared[pair] = i
    return ()


class OverlapReduction:
    """Every original variable reads a signed free, pinned or surviving exact-one coordinate."""

    def __init__(self, rows, size):
        rows = tuple(tuple(row) for row in rows)
        if any(len(row) > 3 or any(not 1 <= abs(v) <= size for v in row) for row in rows):
            raise ValueError("expected signed width-three exact-one incidences")
        self.mapping = {v: (v, 0) for v in range(size+1)}
        live = list(rows)
        while True:
            resolved = []
            for row in live:
                literals = []
                for v in row:
                    root, flip = self.mapping[abs(v)]
                    literals.append((root, flip ^ int(v < 0)))
                resolved.append(literals)
            selected = first_overlap(resolved)
            if not selected:
                self.rows = [tuple(-v if f else v for v, f in row) for row in resolved]
                return
            group = [resolved[i] for i in selected]
            cols = sorted({v for row in group for v, _ in row if v})
            options = []
            for bits in product((0, 1), repeat=len(cols)):
                values = {0: 0, **dict(zip(cols, bits))}
                if all(sum(values[v] ^ f for v, f in row) == 1 for row in group):
                    options.append(values)
            if not options:
                self.rows = None
                return
            assert len(options) <= 3
            signature = {v: tuple(w[v] for w in options) for v in cols}
            anchors = []
            if len(options) == 3:
                anchors = [v for v, _ in group[0]]
            elif len(options) == 2:
                anchors = [next(v for v in cols if signature[v][0] != signature[v][1])]
            lookup = {(0,)*len(options): (0, 0), (1,)*len(options): (0, 1)}
            for v in anchors:
                pattern = signature[v]
                lookup[pattern] = v, 0
                lookup[tuple(1-b for b in pattern)] = v, 1
            changes = {v: lookup[pattern] for v, pattern in signature.items()}
            for name, (v, sign) in self.mapping.items():
                if v in changes:
                    root, flip = changes[v]
                    self.mapping[name] = root, sign ^ flip
            removed = set(selected[1:] if len(options) == 3 else selected)
            live = [row for i, row in enumerate(live) if i not in removed]

    def packets(self):
        packets = {}
        for row in self.rows:
            literals = sorted(row, key=abs)
            scope = tuple(map(abs, literals))
            packets[scope] = {bits for bits in product((0, 1), repeat=3)
                              if sum(b == int(v > 0) for v, b in zip(literals, bits)) != 1}
        return packets

    def readout(self, original):
        result = {}
        for name, (v, sign) in original.items():
            root, flip = self.mapping[v]
            result[name] = root, sign ^ flip
        return result


def reduced_print(rows, names):
    instance = signed_incidence(rows, tuple(names))
    if instance is None:
        return None, None
    model = OverlapReduction(instance.rows, instance.size)
    if model.rows is None:
        return None, None
    return model, model.readout(instance.readout)


def paired_paths(rows, activities=None):
    """Give each twice-occurring variable one weighted path between clause vertices."""
    uses = defaultdict(list)
    for i, row in enumerate(rows):
        for v in row:
            uses[abs(v)].append((i, int(v < 0)))
    if any(len(ends) > 2 for ends in uses.values()):
        raise UnsupportedPackets("a reduced name appears in more than two exact-one rows")
    if any(len(ends) == 1 for ends in uses.values()):
        return None, {}
    graph, readout = nx.Graph(), {}
    graph.add_nodes_from(range(len(rows)))
    for v, ((a, flip), (b, other)) in uses.items():
        weights = (1, 1) if activities is None else activities[v]
        middle = len(graph)
        graph.add_edge(a, middle, weight=weights[1 ^ flip])
        if flip == other:
            graph.add_edge(middle, middle+1, weight=weights[flip])
            graph.add_edge(middle+1, b, weight=1)
        else:
            graph.add_edge(middle, b, weight=weights[flip])
        readout[v] = a, middle, flip
    return graph, readout


def matching_core_word(rows, names):
    rows = tuple(rows)
    model, mapping = reduced_print(rows, names)
    if model is None:
        return None
    graph, uses = paired_paths(model.rows)
    if graph is None:
        edges, lists, ports = packet_graph(model.packets())
        selected = degree_factor(edges, lists)
        if selected is None:
            return None
        values = {v: int(e in selected) ^ flip for v, (e, flip) in ports.items()}
    else:
        mates = maximum_matching(graph, require_perfect=True)
        if mates is None:
            return None
        values = {v: int(mates[a] == middle) ^ flip for v, (a, middle, flip) in uses.items()}
    word = {v: values.get(root, 0) ^ flip for v, (root, flip) in mapping.items()}
    if not all(any(word[abs(v)] == int(v > 0) for v in row) for row in rows):
        raise ArithmeticError("matching failed the original physical exact-one print")
    return word


def matching_core_score(rows, names, weights, prime):
    model, mapping = reduced_print(tuple(rows), names)
    if model is None:
        return 0
    pairs, scale = physical_activity_products(mapping, weights, prime)
    graph, uses = paired_paths(model.rows, pairs)
    if graph is None:
        return planar_table_score(model.packets(), pairs, scale, prime)
    for v in pairs.keys()-uses.keys():
        scale = scale*sum(pairs[v]) % prime
    return scale*plane_matching_sum(graph, prime) % prime


def matching_padded_word(rows, names):
    return padded_packing_word(rows, names, matching_core_word)


def predict_matching_bit(rows, names):
    try:
        return matching_padded_word(rows, names) is not None
    except ValueError:
        return False


def matching_padded_score(rows, weights, prime):
    return signed_padded_score(rows, weights, prime, matching_core_score)
