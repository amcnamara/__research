"""Set only unary lane observations and calibrate native passage to planar independent set."""

from fractions import Fraction

import networkx as nx

from check_direction_basis_choices_on_original_planar_sat_words import measurement
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes


def five_calibration_edges(graph):
    if (graph.is_multigraph() or nx.number_of_selfloops(graph) or len(graph) < 38
            or set(dict(graph.degree).values()) != {3}):
        raise ValueError("expected a simple cubic graph with at least 38 vertices")
    rest = graph.copy()
    edges = []
    for _ in range(5):
        u, v = min((min(a,b),max(a,b)) for a,b in rest.edges())
        edges.append((u,v))
        rest.remove_nodes_from(set(graph[u]) | set(graph[v]))
    assert graph.subgraph([v for edge in edges for v in edge]).number_of_edges() == 5
    return tuple(edges)


def unary_threshold(graph, order, target):
    n = len(graph)
    if not 0 <= target <= n or len(order) != n or set(order) != set(graph):
        raise ValueError("supply a vertex-count target and a complete order")
    strength = 2*n+31
    pivots = (7*strength+6)*n//2
    threshold = Fraction(45*pivots,16*strength)
    thick = set()
    base = 7*n + graph.number_of_edges() + 20
    for v in order:
        increment = 2+len(set(graph[v]) & thick)
        if base+increment-target >= threshold:
            num_aligned = (threshold.numerator-1)//threshold.denominator - (base-target)
            assert 0 <= num_aligned < 5
            base += num_aligned
            assert base-target < threshold <= base-target+1
            return thick, num_aligned, base
        thick.add(v)
        base += increment
    raise ValueError("the host failed to cross the native cutoff")


def independent_subset(graph, selected):
    """Every deletion removes an induced edge. The retained size is at least |S|−e(S)."""
    result = set(selected)
    for u,v in graph.edges():
        if u in result and v in result:
            result.remove(v)
    return result


def ordinary_table_range(layout, pins, observations):
    """Sum the exact ranges of received ordinary star tables on a product of unary domains."""
    known = dict(pins)
    for names, bit in observations:
        if len(names) != 1 or bit not in (0,1):
            raise ValueError("expected a Boolean single-site observation")
        name, = names
        if name in known and known[name] != bit:
            raise ValueError("incompatible unary observations")
        known[name] = bit
    total = 0
    for kind, _, ends, weight in layout.prices.tables:
        if kind != 0:
            continue
        low, high = [0,0], [0,0]
        for j, pair in enumerate(zip(*ends,strict=True)):
            fixed = []
            for lit in pair:
                (name,), truth = measurement(layout.native,(lit,),0)
                fixed.append(None if name not in known else int(known[name] != truth))
            low[j//15] += fixed == [1,1]
            high[j//15] += 0 not in fixed
        total += weight*(min(high)-min(low))
    return total


class UnaryPlanarSelection:
    def __init__(self, layout, target):
        self.layout = layout
        graph = layout.graph
        self.target = target
        self.edges = five_calibration_edges(graph)
        self.thick, aligned, self.base = unary_threshold(graph,layout.order,target)
        self.aligned = frozenset(self.edges[:aligned])
        labels = {}
        for i, (u,v) in enumerate(self.edges):
            labels[u] = 0
            labels[v] = int(i >= aligned)
        self.truth = layout.fixed
        self.observations = []
        for v in layout.order:
            level = 2+int(v in self.thick)
            own = set(layout.mixed[v]) - set(layout.opposite[v]) - {layout.special[v]}
            ends = (layout.opposite[v],own)
            false_lanes = set(layout.slots[0][:level] + layout.slots[1][:level])
            for i,bank in enumerate(ends):
                pure = sorted({layout.layers[site] for site,_ in bank}
                              - set(layout.slots[0]) - set(layout.slots[1]))
                if i == 0:
                    false_lanes.add(pure.pop(0))
                if v in labels:
                    false_lanes.add(pure[labels[v]])
            for site,sign in layout.mixed[v]:
                if (site,sign) == layout.special[v]:
                    self.truth |= sign << site
                else:
                    false = int(layout.layers[site] in false_lanes)
                    self.truth |= (sign ^ false) << site
                    self.observations.append(measurement(layout.native,((site,sign),),false))
        self.observations = tuple(self.observations)

    @classmethod
    def received(cls, printed, target):
        return cls(MeasuredCoverLanes(printed,compact_prefix=False),target)

    def section(self, selected):
        selected = frozenset(selected)
        if not selected <= set(self.layout.graph):
            raise ValueError("chosen vertex is outside the free graph")
        return self.truth ^ sum(1 << self.layout.special[v][0] for v in selected)

    def selected(self, named):
        result = set()
        for v,lit in self.layout.special.items():
            (site,),offset = measurement(self.layout.native,(lit,),0)
            if named[site] ^ offset:
                result.add(v)
        return result

    def price(self, selected):
        selected = frozenset(selected)
        return self.base-len(selected)+self.layout.graph.subgraph(selected).number_of_edges()
