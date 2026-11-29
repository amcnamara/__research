"""Order an anonymous robust print's old wires by their opposite reference occurrences."""

from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt

from corner_classes_on_anonymous_reference_hubs import CornerRelation, name_with_corner_relation
from individualizing_prime_side_reference_hubs import (
    arbitrary_side_line_tuple, peeling_indices, received_reference,
)
from recover_old_clauses_from_robust_reprints import decode_scopes, recover_parity_scopes
from sampler_local_views import mgg_edges


def numbered_reference(side):
    graph = {v: set() for v in range(side * side)}
    for u, v in mgg_edges(side):
        graph[u].add(v)
        graph[v].add(u)
    return graph


def refined_classes(left, right, pins):
    """Common color numbers on the two graphs, respecting the proposed vertex pairs."""
    left_colors = {v: 0 for v in left}
    right_colors = {v: 0 for v in right}
    for color, (v, w) in enumerate(pins.items(), 1):
        left_colors[v] = right_colors[w] = color
    previous = len(set(left_colors.values()))
    while True:
        signatures = [
            {v: (colors[v], tuple(sorted(colors[w] for w in graph[v]))) for v in graph}
            for graph, colors in ((left, left_colors), (right, right_colors))
        ]
        types = sorted(set(signatures[0].values()) | set(signatures[1].values()))
        rank = {key: i for i, key in enumerate(types)}
        left_colors, right_colors = (
            {v: rank[key] for v, key in table.items()} for table in signatures
        )
        left_sizes = Counter(left_colors.values())
        if left_sizes != Counter(right_colors.values()):
            return None
        if len(types) == previous:
            return left_colors, right_colors, left_sizes
        previous = len(types)


class ReferenceFrame:
    """A bounded list of coordinate parameters whose correct images determine every hub."""

    def __init__(self, side, graph):
        self.side = side
        self.base = graph
        self.direct = side < 17
        if not self.direct:
            self.relation = CornerRelation(graph)
            self.missing = {j for j in range(side)
                            if frozenset(side*i+j for i in range(side)) not in self.relation.parts}
            self.direct = side - len(self.missing) < 2
        if self.direct:
            self.parameters = tuple(graph)
            return
        self.seed = (1, side+1, side, side+1)
        offsets = arbitrary_side_line_tuple(side, 1)
        self.axes = (
            [(side*i+1, side*j+1) for i, j in offsets],
            [(side+i, side+j) for i, j in offsets],
        )
        _, _, extra = peeling_indices(side, self.missing)
        self.exceptions = tuple(side*i+j for i, j in extra)
        edges = [v for axis in self.axes for edge in axis for v in edge]
        self.parameters = tuple(dict.fromkeys((*self.seed, *edges, *self.exceptions)))
        self.standard_names = self.names(graph, self.relation, {v: v for v in self.parameters})

    def names(self, graph, relation, images):
        seed = tuple(images[v] for v in self.seed)
        axes = [[(images[u], images[v]) for u, v in axis] for axis in self.axes]
        extra = [images[v] for v in self.exceptions]
        return name_with_corner_relation(graph, relation, self.missing, seed, axes, extra, compact_names=True)

    def complete(self, target, relation, images):
        if self.direct:
            return images
        try:
            names = self.names(target, relation, images)
        except (ValueError, KeyError, StopIteration):
            return None
        by_name = {key: v for v, key in names.items()}
        if by_name.keys() != set(self.standard_names.values()):
            return None
        return {i: by_name[key] for i, key in self.standard_names.items()}


def reference_charts(target):
    """Yield every isomorphism from the known numbered grid to the received simple graph."""
    side = isqrt(len(target))
    if not target or side * side != len(target):
        raise ValueError("the reference must have a positive square number of hubs")
    template = numbered_reference(side)
    frame = ReferenceFrame(side, template)
    target_relation = None
    pending = [{}]
    while pending:
        pins = pending.pop()
        result = refined_classes(template, target, pins)
        if result is None:
            continue
        left, right, sizes = result
        blocks = defaultdict(list)
        for v, color in right.items():
            blocks[color].append(v)
        ambiguous = [v for v in frame.parameters if sizes[left[v]] > 1]
        if ambiguous:
            pivot = min(ambiguous, key=lambda v: (sizes[left[v]], v))
            for image in blocks[left[pivot]]:
                pending.append({**pins, pivot: image})
            continue
        if len(sizes) == len(target):
            chart = {v: blocks[color][0] for v, color in left.items()}
        else:
            if target_relation is None and not frame.direct:
                target_relation = CornerRelation(target)
            images = {v: blocks[left[v]][0] for v in frame.parameters}
            chart = frame.complete(target, target_relation, images)
        if chart is None or len(set(chart.values())) != len(target):
            continue
        if all(chart[v] == w for v, w in pins.items()) and all(
                {chart[w] for w in template[v]} == target[chart[v]] for v in template):
            yield chart


class OrderedOldFormula:
    """Recover an ordered clause matrix and its actual old wire names in each reference chart."""

    def __init__(self, geometry, *, reference=None):
        self.graph, hubs, self.final_hubs = received_reference(geometry) if reference is None else reference
        self.clauses = geometry.final_clauses
        old = {abs(x) for clause in self.clauses.values() for x in clause}
        self.operand_hubs = {v: [] for v in old}
        gate_modules = defaultdict(set)
        adjacent = defaultdict(set)
        for module, gate in geometry.gate_at.items():
            gate_modules[gate].add(module)
        for triple in geometry.crossing:
            for x, y in combinations((geometry.module_at[v] for v in triple), 2):
                adjacent[x].add(y)
                adjacent[y].add(x)
        for hub, sites in hubs.items():
            attached = {geometry.module_at[v] for v in sites if len(geometry.clean_neighbors[v]) == 64}
            if attached:
                module, = attached
                gate = geometry.gate_at[module]
                opposite, = gate_modules[gate] - adjacent[module] - {module}
                wire = geometry.wire_at[opposite]
                if wire in old:
                    self.operand_hubs[wire].append(hub)
        if any(not ports for ports in self.operand_hubs.values()):
            raise ValueError("an original wire has no opposite reference occurrence")

    def presentation(self, chart):
        rank = {hub: i for i, hub in chart.items()}
        def first(ports):
            return min(rank[v] for v in ports)
        wires = tuple(sorted(self.operand_hubs, key=lambda v: first(self.operand_hubs[v])))
        gates = sorted(self.clauses, key=lambda g: first(self.final_hubs[g]))
        numbered = {wire: i for i, wire in enumerate(wires, 1)}
        def row(gate):
            literals = [numbered[abs(x)] * (1 if x > 0 else -1) for x in self.clauses[gate]]
            return tuple(sorted(literals, key=abs))
        return tuple(row(g) for g in gates), wires

    def presentations(self):
        for chart in reference_charts(self.graph):
            yield self.presentation(chart)

    def least_code(self):
        return min(code for code, _ in self.presentations())

    @classmethod
    def from_print(cls, clauses):
        _, geometry = decode_scopes(*recover_parity_scopes(clauses), retain_geometry=True)
        return cls(geometry)
