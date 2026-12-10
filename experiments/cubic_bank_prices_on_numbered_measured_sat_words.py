"""Recover a signed cubic bank price and lift a minimizing graph cut to every native name."""

from collections import Counter
from itertools import combinations

import networkx as nx

from coupled_lane_choices_on_measured_planar_sat_words import submodular_network
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from parity_restricted_cuts_on_measured_planar_sat_words import ParityRestrictedBankCut
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def bank_polynomial(tables):
    terms = Counter()
    for variables, table, weight in tables:
        coefficients = list(table)
        for j in range(len(variables)):
            for mask in range(len(coefficients)):
                if mask >> j & 1:
                    coefficients[mask] -= coefficients[mask ^ (1 << j)]
        for mask, coefficient in enumerate(coefficients):
            monomial = tuple(v for j, v in enumerate(variables) if mask >> j & 1)
            terms[monomial] += weight * coefficient
    return {term: weight for term, weight in terms.items() if weight}


def cubic_switches(terms, n):
    # Each pair difference is affine in all other coordinates. Both extrema are attainable.
    lower, upper = Counter(), Counter()
    for term, value in terms.items():
        if len(term) == 2:
            lower[term] += value
            upper[term] += value
        elif len(term) == 3:
            for pair in combinations(term, 2):
                lower[pair] += min(0, value)
                upper[pair] += max(0, value)
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    for pair in lower.keys() | upper.keys():
        if lower[pair] < 0 < upper[pair]:
            raise ValueError("a mixed second difference has both signs")
        if lower[pair] or upper[pair]:
            graph.add_edge(*pair, switch=int(upper[pair] > 0))
    gauge = {}
    for vertex in range(n):
        if vertex in gauge:
            continue
        gauge[vertex] = 0
        for i, j in nx.bfs_edges(graph, vertex):
            gauge[j] = gauge[i] ^ graph[i][j]['switch']
    if any(gauge[i] ^ gauge[j] != edge['switch'] for i, j, edge in graph.edges(data=True)):
        raise ValueError("the cubic pair signs are inconsistent on a cycle")
    return gauge


def switch_terms(terms, gauge):
    switched = Counter()
    for term, coefficient in terms.items():
        toggled = [v for v in term if gauge[v]]
        fixed = [v for v in term if not gauge[v]]
        for size in range(len(toggled)+1):
            for chosen in combinations(toggled, size):
                switched[tuple(sorted((*fixed, *chosen)))] += (-1)**size * coefficient
    return {term: value for term, value in switched.items() if value}


class CubicMeasuredBankCut(ParityRestrictedBankCut):
    def _read_prices(self):
        self.terms = bank_polynomial(self.local_tables(3))

    def cost(self, mask):
        return sum(value for term, value in self.terms.items() if all(mask >> i & 1 for i in term))

    def cut_network(self):
        n = len(self.moves)
        gauge = cubic_switches(self.terms, n)
        terms = switch_terms(self.terms, gauge)
        linear = {v: terms.get((v,), 0) for v in range(n)}
        pairs = Counter({term: value for term, value in terms.items() if len(term) == 2})
        # The inherited cut solver uses n and n+1 for its two real terminals.
        auxiliary = n + 2
        for term, value in terms.items():
            if len(term) != 3:
                continue
            weight = abs(value)
            linear[auxiliary] = weight * (1 if value > 0 else 2)
            for v in term:
                pairs[v, auxiliary] -= weight
            if value > 0:
                for pair in combinations(term, 2):
                    pairs[pair] += weight
            auxiliary += 1
        return submodular_network(linear, pairs, n, n+1), gauge


def received_cubic_word(printed, pins, observations, *, max_parities=1):
    reader = NumberedCyclicSAT(printed)
    repair = MeasuredNativeRepair(reader, pins, observations)
    return CubicMeasuredBankCut(repair, max_parities=max_parities).complete()
