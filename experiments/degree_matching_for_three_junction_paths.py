"""Choose disjoint three-scope paths with prescribed center roles and local pair menus."""

from collections import Counter
from math import gcd

import networkx as nx


class MissingPathCover(ValueError):
    def __init__(self, message, centers=(), ends=()):
        super().__init__(message)
        self.centers = frozenset(centers)
        self.ends = frozenset(ends)


def tied_packet_centers(groups):
    """Identify a role from its full eight-corner histogram, allowing variable switches."""
    centers = set()
    for scope, counts in groups.items():
        values = sorted([0]*(8-len(counts)) + list(counts.values()))
        residual = [v-values[0] for v in values]
        common = gcd(*residual)
        if not common:
            return None
        shape = tuple(v//common for v in residual)
        if shape == (0, 4, 4, 4, 6, 6, 6, 9):
            centers.add(scope)
        elif shape not in ((0, 3, 3, 3, 6, 8, 8, 8), (0, 4, 4, 4, 5, 5, 5, 12),
                           (0, 2, 2, 2, 3, 10, 10, 10)):
            return None
    return centers


def select_end_pairs(ends, menus):
    """Find a two-to-one center/end allocation or identify an incompatible local or Hall condition."""
    ends = set(ends)
    if len(ends) != 2*len(menus):
        raise MissingPathCover("a full path cover needs two ends per center")
    required, permitted = {}, {}
    for center, pairs in menus.items():
        pairs = {frozenset(pair) for pair in pairs}
        if not pairs:
            raise MissingPathCover("a center has no admissible end pair", [center])
        options = set.union(*(set(pair) for pair in pairs))
        if len(options) > 3 or not options <= ends or any(len(pair) != 2 for pair in pairs):
            raise ValueError("expected pairs drawn from at most three different known ends")
        required[center] = set.intersection(*(set(pair) for pair in pairs))
        permitted[center] = options
    used = Counter(v for required_set in required.values() for v in required_set)
    for v, count in used.items():
        if count > 1:
            raise MissingPathCover("multiple centers require the same end",
                                   [c for c in required if v in required[c]], [v])
    demand = {c: 2-len(req) for c, req in required.items() if len(req) < 2}
    if not demand:
        return required
    remaining = ends - used.keys()
    source, sink = object(), object()
    graph = nx.DiGraph()
    for center, amount in demand.items():
        node = ("center", center)
        graph.add_edge(source, node, capacity=amount)
        for v in permitted[center] & remaining:
            graph.add_edge(node, ("end", v), capacity=len(remaining)+1)
    for v in remaining:
        graph.add_edge(("end", v), sink, capacity=1)
    residual = nx.algorithms.flow.preflow_push(graph, source, sink)
    if residual.graph["flow_value"] < len(remaining):
        reached, pending = {source}, [source]
        while pending:
            node = pending.pop()
            for other, data in residual[node].items():
                if other not in reached and data["flow"] < data["capacity"]:
                    reached.add(other)
                    pending.append(other)
        deficient = {c for c in demand if ("center", c) in reached}
        neighbors = {v for c in deficient for v in permitted[c] & remaining}
        raise MissingPathCover("remaining center demands exceed their available ends", deficient, neighbors)
    for c in demand:
        for v in permitted[c] & remaining:
            if residual[("center", c)][("end", v)]["flow"]:
                required[c].add(v)
    return required


def minimum_cost_end_pairs(ends, costs):
    """Minimize the total chosen-pair cost at centers with at most three candidate ends."""
    ends = set(ends)
    # This also checks geometric feasibility, including missing pairs and Hall obstructions.
    feasible = select_end_pairs(ends, costs)
    if not costs:
        return feasible, 0
    if any(type(value) is not int or value < 0 for table in costs.values() for value in table.values()):
        raise ValueError("pair costs must be nonnegative integers")
    tables = {c: {frozenset(pair): value for pair, value in table.items()} for c, table in costs.items()}
    forbidden = 1 + sum(max(table.values()) for table in tables.values())
    graph = nx.Graph()
    for center, table in tables.items():
        neighbors = frozenset().union(*table)
        for v in neighbors:
            # With three neighbors, choosing the other two omits exactly v.
            reward = table.get(neighbors - {v}, forbidden) if len(neighbors) == 3 else 0
            for slot in range(2):
                graph.add_edge(("center", center, slot), ("end", v), weight=reward)
    matching = nx.max_weight_matching(graph, maxcardinality=True)
    selected = {c: set() for c in costs}
    for first, second in matching:
        slot, end = (first, second) if first[0] == "center" else (second, first)
        selected[slot[1]].add(end[1])
    return selected, sum(tables[c][frozenset(pair)] for c, pair in selected.items())
