"""Encode signed cut disagreements in native SAT measurements on disjoint physical paths."""

from collections import defaultdict
from itertools import product

import networkx as nx

from check_direction_basis_choices_on_original_planar_sat_words import measurement
from contracting_clean_phases_in_buffered_planar_sat import fill_order
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import tune_additive_cutoff
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from minimizing_planar_fano_bands import Factor, eliminate
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


class BinaryPathClauses:
    """Choose signed lane occurrences, then constrain consecutive copies of each cut variable."""

    def __init__(self, layout, predicates, max_failures):
        self.layout = layout
        self.predicates = tuple(predicates)
        if (not self.predicates or not 0 <= max_failures <= len(self.predicates)
                or any(a not in (0,1) or b not in (0,1) for _,a,_,b in self.predicates)):
            raise ValueError("expected binary forbidden assignments and a valid decision budget")
        variables = {v for _,_,v,_ in self.predicates} | {u for u,_,_,_ in self.predicates}
        self.variables = sorted(variables)
        self.index = {v: i for i,v in enumerate(self.variables)}
        active = len(self.predicates)
        self.thick, zeros, self.base = tune_additive_cutoff(layout.graph, layout.order, active, 0, max_failures)
        self.padding = (0,) * zeros + (1,) * (len(layout.order)-active-zeros)
        reserved = set(layout.slots[0] + layout.slots[1])
        self.paths = defaultdict(list)
        self.ends, self.forced, self.rotations = {}, {}, {}
        self.observations = []
        colors = nx.coloring.greedy_color(layout.graph, strategy="largest_first")
        if max(colors.values()) >= 4 or any(colors[u] == colors[v] for u, v in layout.graph.edges):
            raise ArithmeticError("invalid four-coloring of a cubic graph")
        for i, v in enumerate(layout.order):
            p = 2 + int(v in self.thick)
            background = set(layout.slots[0][:p] + layout.slots[1][:p])
            self.forced[v] = {site for site, _ in layout.mixed[v] if layout.layers[site] in background}
            opposite = sorted((lit for lit in layout.opposite[v] if layout.layers[lit[0]] not in reserved),
                              key=lambda lit: layout.layers[lit[0]])
            same = sorted((lit for lit in set(layout.mixed[v])-set(layout.opposite[v])-{layout.special[v]}
                           if layout.layers[lit[0]] not in reserved), key=lambda lit: layout.layers[lit[0]])
            a, b = opposite[colors[v]], same[0]
            self.rotations[v] = a, opposite[0]
            self.ends[v] = a, b
            for lit in layout.mixed[v]:
                if lit in (a, b) and i < active:
                    continue
                if lit in (a, b):
                    false = self.padding[i - active]
                else:
                    false = int(lit[0] in self.forced[v])
                self.observations.append(measurement(layout.native, (lit,), false))
            if i < active:
                u, left, w, right = self.predicates[i]
                self.paths[u].append((a, 1 ^ left))
                self.paths[w].append((b, 1 ^ right))
        for u in self.variables:
            path = self.paths[u]
            for (a,x), (b,y) in zip(path, path[1:]):
                self.observations.append(measurement(layout.native, (a,b), x ^ y))
        self.observations = tuple(self.observations)

    def section(self, bits):
        if len(bits) != len(self.variables) or any(z not in (0,1) for z in bits):
            raise ValueError("one cut bit per variable is required")
        x = self.layout.fixed
        for i,v in enumerate(self.layout.order):
            if i < len(self.predicates):
                u, left, w, right = self.predicates[i]
                a = int(bits[self.index[u]] == left)
                b = int(bits[self.index[w]] == right)
            else:
                a = b = self.padding[i - len(self.predicates)]
            false = set(self.forced[v])
            false.update(lit[0] for lit, use in zip(self.ends[v], (a,b)) if use)
            for site, sign in self.layout.mixed[v]:
                x |= (sign ^ int(site in false)) << site
        return x

    def read(self, named):
        result = []
        for u in self.variables:
            phases = set()
            for lit, shift in self.paths[u]:
                (site,), offset = measurement(self.layout.native, (lit,), 0)
                phases.add(named[site] ^ offset ^ shift)
            if len(phases) != 1:
                raise ValueError("inconsistent occurrence path")
            result.append(phases.pop())
        return tuple(result)

    def errors(self, bits):
        return sum(bits[self.index[u]] == a and bits[self.index[v]] == b for u,a,v,b in self.predicates)


class BinaryPathCut(BinaryPathClauses):
    """A signed edge fails on two complementary pairs, represented at separate native bundles."""

    def __init__(self, layout, edges, max_disagreements):
        self.edges = tuple(edges)
        if any(u == v or b not in (0,1) for u,v,b in self.edges):
            raise ValueError("expected signed loopless edges")
        super().__init__(layout, [(u,a,v,a^(1-b)) for u,v,b in self.edges for a in (0,1)],
                         max_disagreements)


def ternary_clause_program(rows):
    """The ten binary clauses have optimized cost three plus the original ternary failure."""
    rows = tuple(tuple(row) for row in rows)
    if not rows or any(len(row) != 3 or 0 in row or len(set(map(abs,row))) != 3 for row in rows):
        raise ValueError("expected proper signed input triples")
    offset = max(abs(x) for row in rows for x in row) + 1
    predicates = []
    for i, (a,b,c) in enumerate(rows):
        y = offset+i
        binary = [(a,a),(b,b),(c,c),(y,y),(-a,-b),(-a,-c),(-b,-c),(a,-y),(b,-y),(c,-y)]
        predicates.extend((abs(u),int(u < 0),abs(v),int(v < 0)) for u,v in binary)
    return tuple(predicates)


def optimize_received_width(printed, pins, observations, width, order=None):
    """Backtrace the earlier exact elimination on the acquired full two-component price table."""
    reader = NumberedCyclicSAT(printed)
    cut = MeasuredBankCut(MeasuredNativeRepair(reader, pins, observations))
    if not cut.full:
        raise ValueError("the acquired phase coordinates must span the full measured fiber")
    graph = nx.Graph()
    graph.add_nodes_from(range(len(cut.moves)))
    graph.add_edges_from(cut.interactions)
    if order is not None and (len(order) != len(graph) or set(order) != set(graph)):
        raise ValueError("incomplete phase elimination order")
    order, actual_width = fill_order(graph, order)
    if actual_width > width:
        raise ValueError("the phase elimination exceeds the supplied width budget")
    factors = [Factor((), {(): cut.constant})]
    for i, value in enumerate(cut.unaries):
        factors.append(Factor((i,), {(0,): 0, (1,): value}))
    for edge, value in cut.interactions.items():
        factors.append(Factor(edge, {(a,b): value*a*b for a,b in product((0,1), repeat=2)}))
    price, choices, _ = eliminate(factors, order)
    mask = sum(bit << i for i, bit in choices.items())
    actual, named = reader.native.complete(cut.exterior(mask))
    if actual != price:
        raise ArithmeticError("the optimal measured table did not lift to its stated native cost")
    return actual, named, actual_width
