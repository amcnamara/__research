"""Map an Exact Cover set system to feasible measured lanes of the original SAT print."""

from collections import Counter
from fractions import Fraction

import networkx as nx

from check_direction_basis_choices_on_original_planar_sat_words import measurement, physical_name
from check_extensive_measured_lane_constraints_on_planar_sat_stars import layers_of_received_pairs
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices


class CoverParities:
    """Triple and singleton selections carry weight one. Each paired accumulator costs one in total."""

    def __init__(self, elements, triples, *, reserve_pairs=0):
        self.elements = elements
        self.triples = tuple(tuple(t) for t in triples)
        if (elements < 3 or elements % 3 or
                any(len(t) != 3 or len(set(t)) != 3 or min(t) < 0 or max(t) >= elements
                    for t in self.triples)):
            raise ValueError("expected triples on a universe of size 3q")
        self.charged = len(self.triples) + elements
        self.rows = []
        self.prefixes = []
        last = self.charged
        for i in range(elements):
            terms = [j for j, t in enumerate(self.triples) if i in t]
            terms.append(len(self.triples) + i)
            while len(terms) > 3:
                a, b, *rest = terms
                self.rows.extend((((a, b, last), 0), ((last, last + 1), 1)))
                self.prefixes.append((a, b))
                terms = [last, *rest]
                last += 2
            self.rows.append((tuple(terms), 1))
        self.pairs = max(reserve_pairs, len(self.prefixes))
        self.size = self.charged + 2 * self.pairs
        for v in range(last, self.size, 2):
            self.rows.append(((v, v + 1), 1))
        assert max(Counter(i for row, _ in self.rows for i in row).values()) <= 3

    def complete(self, selected):
        if len(selected) != len(self.triples) or any(b not in (0, 1) for b in selected):
            raise ValueError("one Boolean choice per input triple is required")
        values = list(selected)
        for i in range(self.elements):
            values.append(1 ^ (sum(b for b, t in zip(selected, self.triples) if i in t) % 2))
        for a, b in self.prefixes:
            x = values[a] ^ values[b]
            values.extend((x, 1 ^ x))
        values += [0, 1] * (self.pairs - len(self.prefixes))
        assert all(sum(values[i] for i in row) % 2 == rhs for row, rhs in self.rows)
        return tuple(values)


def tune_cutoff(graph, order, system):
    """Choose a thick prefix and at most three inactive zero bits without solving the cover."""
    return tune_additive_cutoff(graph, order, system.size, system.pairs, system.elements // 3)


def tune_additive_cutoff(graph, order, active, constant_ones, target):
    """Calibrate the registered native threshold for inactive padding and a priced integer feature sum."""
    n = len(graph)
    if len(order) != n or set(order) != set(graph) or set(dict(graph.degree()).values()) != {3}:
        raise ValueError("expected an order of the free cubic graph")
    strength = 2 * n + 31
    pivots = (7 * strength + 6) * n // 2
    cutoff = Fraction(45 * pivots, 16 * strength)
    candidate = 9*n - 2*(active - constant_ones) + 2*target
    if candidate >= cutoff or n - active < 3:
        raise ValueError("the source needs more freely available padding bundles")
    thick = set()
    for v in order:
        candidate += 2 + sum(u in thick for u in graph[v])
        thick.add(v)
        if candidate >= cutoff:
            zeros = (candidate - cutoff) // 2 + 1
            assert 1 <= zeros <= 3 and candidate - 2*zeros < cutoff <= candidate - 2*zeros + 2
            return thick, zeros, candidate - 2*zeros - 2*target
    raise ValueError("the all-thick endpoint is too cheap on this source")


def diamond_order(graph):
    """Recover the cyclic blocks and their ornaments solely from the free cubic graph."""
    cut = graph.copy()
    cut.remove_edges_from(list(nx.bridges(graph)))
    parts = list(nx.connected_components(cut))
    main = max(parts, key=len)
    core = cut.subgraph(main)
    core_degree = dict(core.degree())
    old = {v for v, d in core_degree.items() if d == 3}
    side = {v: part for part in parts if part is not main for v in part}
    skeleton = nx.Graph()
    interiors = {}
    for u in sorted(old):
        for a in core[u]:
            if core_degree[a] != 2:
                raise ValueError("expected a subdivided old edge")
            b, = set(core[a]) - {u}
            if core_degree[b] != 2:
                raise ValueError("expected two interior vertices per old edge")
            v, = set(core[b]) - {a}
            if v not in old or v == u:
                raise ValueError("invalid old edge endpoint")
            if u >= v:
                continue
            if skeleton.has_edge(u, v):
                raise ValueError("the cyclic diamond host must have a simple skeleton")
            skeleton.add_edge(u, v)
            left, = set(graph[a]) - main
            right, = set(graph[b]) - main
            interiors[u,v] = {a, b} | side[left] | side[right]
            if len(interiors[u,v]) != 12:
                raise ValueError("unexpected ornament sizes")
    inner = nx.Graph()
    inner.add_nodes_from(old)
    inner.add_edges_from((u,v) for u,v in skeleton.edges if set(skeleton[u]) & set(skeleton[v]))
    cells = {min(c): set(c) for c in nx.connected_components(inner)}
    cell_of = {v: i for i,c in cells.items() for v in c}
    ring = nx.Graph()
    for u, v in skeleton.edges:
        i, j = cell_of[u], cell_of[v]
        if i != j:
            ring.add_edge(i, j)
    if (len(cells) < 3 or any(len(c) != 4 for c in cells.values())
            or set(ring) != set(cells) or set(dict(ring.degree()).values()) != {2}
            or not nx.is_connected(ring)):
        raise ValueError("the recovered cells do not form the diamond ring")
    first = min(cells)
    sequence = [first, min(ring[first])]
    while len(sequence) < len(cells):
        following, = set(ring[sequence[-1]]) - {sequence[-2]}
        sequence.append(following)
    successor = dict(zip(sequence, sequence[1:] + sequence[:1], strict=True))
    for (u, v), verts in interiors.items():
        i, j = cell_of[u], cell_of[v]
        owner = i if i == j or successor[i] == j else j
        cells[owner].update(verts)
    order = [v for i in sequence for v in sorted(cells[i])]
    if any(len(c) != 76 for c in cells.values()) or len(order) != len(graph) or set(order) != set(graph):
        raise ValueError("the recovered blocks did not partition the actual free graph")
    return order


class MeasuredCoverLanes:
    """All site IDs, sign offsets, bank classes and base costs are read from the numbered rows."""

    def __init__(self, printed, *, compact_prefix=True):
        self.reader = NumberedCyclicSAT(printed)
        self.native = self.reader.native
        self.ref = self.reader.condition(0)
        self.prices = prices = ObservedFramePrices.received(self.reader)
        self.layers, self.slots = layers_of_received_pairs(self.ref, prices)
        pinned = {}
        for site in range(self.ref.sites):
            if self.ref.pinned >> site & 1:
                signs = prices.literal_signs[site]
                pinned[site] = next(iter(signs)) if len(signs) == 1 else 0
        self.graph = nx.Graph()
        self.mixed = {}
        self.opposite = {}
        self.special = {}
        for kind, groups, ends, _ in prices.tables:
            if kind == 0:
                self.graph.add_edge(*groups)
            if kind != 1:
                continue
            group = groups[0]
            free, partner = ends
            for site, sign in partner:
                pinned[site] = 1 ^ sign
            at, = [k for k, (site, _) in enumerate(free) if len(prices.literal_signs[site]) == 2]
            self.special[group] = free[at]
            other = free[:15] if at >= 15 else free[15:]
            if group in self.mixed:
                assert set(self.mixed[group]) == set(free)
                assert set(self.opposite[group]) == set(other)
            self.mixed[group] = free
            self.opposite[group] = other
        self.pins = {}
        self.fixed = 0
        for site, bit in pinned.items():
            name = physical_name(self.native, site)
            self.pins[abs(name)] = bit ^ 1 ^ int(name < 0)
            self.fixed |= bit << site
        assert self.reader.read_pins(self.pins) == self.fixed
        if not compact_prefix:
            self.order = sorted(self.graph)
        elif len(self.graph) >= 228:
            self.order = diamond_order(self.graph)
        else:
            self.order = []
            used = set()
            while len(used) < len(self.graph):
                v = min(set(self.graph) - used, key=lambda v: (-sum(u in used for u in self.graph[v]), v))
                self.order.append(v)
                used.add(v)

    def compile(self, system, *, single_sites=False):
        return LaneEvidence(self, system, single_sites)


class LaneEvidence:
    def __init__(self, layout, system, single_sites):
        self.layout, self.system = layout, system
        self.single_sites = single_sites
        self.thick, zeros, self.base = tune_cutoff(layout.graph, layout.order, system)
        rows = []
        self.forced = {}
        self.feature = {}
        n = len(layout.order)
        self.padding = (0,) * zeros + (1,) * (n - system.size - zeros)
        for i, v in enumerate(layout.order):
            p = 2 + int(v in self.thick)
            forced = set(layout.slots[0][:p] + layout.slots[1][:p])
            end = layout.mixed[v]
            self.forced[v] = tuple(lit for lit in end if layout.layers[lit[0]] in forced)
            self.feature[v] = tuple(lit for lit in layout.opposite[v] if layout.layers[lit[0]] not in forced)
            rows += [measurement(layout.native, (lit,), 1) for lit in self.forced[v]]
            if single_sites:
                self.feature[v] = self.feature[v][:1]
                rows.append(measurement(layout.native, (layout.special[v],), 1))
            else:
                rows.append(measurement(layout.native, end, 0))
            if i >= system.size:
                rows.append(measurement(layout.native, self.feature[v], self.padding[i - system.size]))
        for terms, rhs in system.rows:
            literals = [lit for i in terms for lit in self.feature[layout.order[i]]]
            rows.append(measurement(layout.native, literals, rhs))
        self.observations = tuple(rows)
        widths = [len(names) for names, _ in rows]
        loads = Counter(i for names, _ in rows for i in names)
        width, load = (3, 3) if single_sites else (39, 5)
        if max(widths) > width or max(loads.values()) > load:
            raise ArithmeticError("the received named measurements exceeded the measured support limits")

    def section(self, features):
        sys = self.system
        if (len(features) != sys.size or any(b not in (0, 1) for b in features)
                or any(sum(features[i] for i in row) % 2 != rhs for row, rhs in sys.rows)):
            raise ValueError("incompatible feature word")
        labels = tuple(features) + self.padding
        x = self.layout.fixed
        for v, z in zip(self.layout.order, labels, strict=True):
            false = {site for site, _ in self.forced[v]}
            if self.single_sites or z:
                false.add(self.layout.special[v][0])
            if z:
                false.add(self.feature[v][0][0])
            for site, sign in self.layout.mixed[v]:
                x |= (sign ^ int(site in false)) << site
        return x

    def read(self, named):
        values = []
        for v in self.layout.order:
            names, offset = measurement(self.layout.native, self.feature[v], 0)
            values.append(offset ^ (sum(named[i] for i in names) % 2))
        return tuple(values)
