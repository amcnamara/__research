"""Read balanced pivot roles and minimize the literal loss through their exterior components."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import lcm

import networkx as nx

from high_girth_tables_for_balanced_pivot_sources import optimal_word
from minimizing_planar_fano_bands import Factor, eliminate, layered_bags
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def exact_replication_scale(list_sizes, half):
    sizes = tuple(list_sizes)
    if half < 1 or not sizes or min(sizes) < 1:
        raise ValueError("positive list sizes and half-degree are required")
    return lcm(*sizes)**(2*half-1)


def disclose_roles(ordered_rows, half=15):
    """The compiler appends a pendant star at each exterior with the pivot degree."""
    rows = list(ordered_rows)
    degrees = Counter(abs(v) for _, a, b in rows for v in (a, b))
    fresh = 1 + max((abs(v) for row in rows for v in row), default=0)
    for site in sorted(v for v, d in degrees.items() if d == 2*half):
        pivot = fresh
        fresh += 1
        for i in range(2*half):
            if i == 0:
                a = site
            else:
                a = fresh
                fresh += 1
            rows.append((pivot if i < half else -pivot, a, fresh))
            fresh += 1
    return rows


class ExteriorComponents:
    def __init__(self, clauses, half=15):
        clauses = list(clauses)
        if half < 1 or any(len(row) != 3 or 0 in row or len(set(map(abs, row))) != 3 for row in clauses):
            raise ValueError("proper signed ternary rows and a positive half-degree are required")
        self.half = half
        degree = Counter(abs(v) for row in clauses for v in row)
        self.pivots = {v for v, d in degree.items() if d == 2*half}
        self.rows = []
        positive = Counter()
        seen = defaultdict(set)
        exterior = nx.Graph()
        for row in clauses:
            entries = [v for v in row if abs(v) in self.pivots]
            if len(entries) != 1:
                raise ValueError("each row must contain one site of the designated degree")
            p, = entries
            a, b = [v for v in row if v != p]
            self.rows.append((p, a, b))
            positive[abs(p)] += int(p > 0)
            seen[abs(p)].update((abs(a), abs(b)))
            exterior.add_edge(abs(a), abs(b))
        if any(positive[p] != half or len(seen[p]) != 4*half for p in self.pivots):
            raise ValueError("the identified pivots must have balanced signs and distinct exterior slots")
        self.sites = {-min(c): tuple(sorted(c)) for c in nx.connected_components(exterior)}
        owner = {v: c for c, sites in self.sites.items() for v in sites}
        self.by_component = defaultdict(list)
        self.interaction = nx.Graph()
        for row in self.rows:
            p, a, _ = row
            c = owner[abs(a)]
            self.by_component[c].append(row)
            self.interaction.add_edge(c, abs(p))

    def _critical_counts(self, c, bits):
        x = dict(zip(self.sites[c], bits))
        counts = defaultdict(lambda: [0, 0])
        for p, a, b in self.by_component[c]:
            if x[abs(a)] == int(a < 0) and x[abs(b)] == int(b < 0):
                counts[abs(p)][p < 0] += 1
        return counts

    def complete_pivots(self, pivots, bit_budget):
        if set(pivots) != self.pivots or any(b not in (0, 1) for b in pivots.values()):
            raise ValueError("one Boolean value per received pivot is required")
        if any(len(sites) > bit_budget for sites in self.sites.values()):
            raise ValueError("exterior enumeration exceeds the supplied bit budget")
        total, exterior = self._minimize_active_rows(pivots)
        return total, dict(pivots) | exterior

    def _minimize_active_rows(self, pivots):
        word = {}
        total = 0
        for c, sites in self.sites.items():
            best = len(self.by_component[c]) + 1
            for bits in product((0, 1), repeat=len(sites)):
                counts = self._critical_counts(c, bits)
                cost = sum(pair[pivots[p]] for p, pair in counts.items() if p in pivots)
                if cost < best:
                    best = cost
                    word.update(zip(sites, bits))
                    if best == 0:
                        break
            total += best
        return total, word

    def pivot_tables(self, bit_budget):
        if any(len(sites) + self.interaction.degree[c] > bit_budget for c, sites in self.sites.items()):
            raise ValueError("local pivot and exterior enumeration exceeds the supplied bit budget")
        return [self._pivot_table(c, self.interaction[c]) for c in self.sites]

    def _pivot_table(self, c, active):
        neighbors = tuple(sorted(active))
        costs = dict.fromkeys(product((0, 1), repeat=len(neighbors)), len(self.by_component[c])+1)
        for bits in product((0, 1), repeat=len(self.sites[c])):
            counts = self._critical_counts(c, bits)
            for key, cost in costs.items():
                offer = sum(counts[p][b] for p, b in zip(neighbors, key))
                if offer < cost:
                    costs[key] = offer
        return Factor(neighbors, costs)

    def solve(self, bit_budget, order=None):
        """Verify the elimination width before allocating the pivot tables."""
        if order is not None:
            order = tuple(order)
            if len(order) != len(self.pivots) or set(order) != self.pivots:
                raise ValueError("the pivot order must be a permutation")
        graph = nx.Graph()
        graph.add_nodes_from(self.pivots)
        for c in self.sites:
            graph.add_edges_from(combinations(self.interaction[c], 2))
        selected = []
        for i in range(len(self.pivots)):
            p = order[i] if order is not None else min(graph, key=lambda v: (graph.degree[v], v))
            adjacent = tuple(graph[p])
            if 1+len(adjacent) > bit_budget:
                raise ValueError("the measured pivot elimination width exceeds the supplied bit budget")
            graph.add_edges_from(combinations(adjacent, 2))
            graph.remove_node(p)
            selected.append(p)
        minimum, pivots, width = eliminate(self.pivot_tables(bit_budget), selected)
        actual, word = self.complete_pivots(pivots, bit_budget)
        if actual != minimum:
            raise ArithmeticError("component backtracking did not recover the pivot price")
        return actual, word, width

    def planar_word(self, period, max_sites):
        """Keep all but one residue of pivot layers and solve each planar strip exactly."""
        if period < 1 or any(len(sites) > max_sites for sites in self.sites.values()):
            raise ValueError("a positive period and sufficient exterior size bound are required")
        retained_pivots = {}
        omitted = []
        lower = width = 0
        # At a leaf component the single pivot uses disjoint exterior sites.
        # Every pivot orientation extends at zero cost there.
        core = self.interaction.subgraph(self.pivots | {c for c in self.sites if self.interaction.degree[c] > 1})
        for vertices in nx.connected_components(core):
            root = min(p for p in vertices if p > 0)
            subgraph = core.subgraph(vertices)
            depth, bags, face_order = layered_bags(subgraph, root)
            pivots = [p for p in vertices if p > 0]
            counts = Counter((depth[p]//2) % period for p in pivots)
            residue = min(range(period), key=lambda r: (counts[r], r))
            cut = {p for p in pivots if (depth[p]//2) % period == residue}
            omitted.extend(cut)
            strips = defaultdict(set)
            for v in vertices-cut:
                strips[(depth[v]-2*residue-1)//(2*period)].add(v)
            for strip in strips.values():
                representatives = {p: (p,) for p in strip if p > 0}
                factors = []
                for c in (v for v in strip if v < 0):
                    neighbors = set(subgraph[c]) & strip
                    if len(neighbors) <= len(self.sites[c]):
                        table = self._pivot_table(c, neighbors)
                        representatives[c] = table.sites
                        factors.append(table)
                    else:
                        representatives[c] = self.sites[c]
                        for row in self.by_component[c]:
                            if abs(row[0]) in neighbors:
                                corner = tuple(int(lit < 0) for lit in row)
                                costs = {key: int(key == corner) for key in product((0, 1), repeat=3)}
                                factors.append(Factor(tuple(map(abs, row)), costs))
                highest = {}
                for i in face_order:
                    for v in sorted(bags[i] & strip):
                        for bit in representatives[v]:
                            highest.setdefault(bit, i)
                cost, bits, local_width = eliminate(factors, reversed(highest))
                lower += cost
                width = max(width, local_width)
                retained_pivots.update((p, b) for p, b in bits.items() if p in self.pivots)
        rebuilt, exterior = self._minimize_active_rows(retained_pivots)
        if rebuilt != lower:
            raise ArithmeticError("local completion did not realize the retained strip cost")
        word = optimal_word(self.rows, exterior)
        loss = sum(all(word[abs(v)] == int(v < 0) for v in row) for row in self.rows)
        if not lower <= loss <= lower + self.half*len(omitted):
            raise ArithmeticError("the recovered word exceeds its removed-star budget")
        return loss, word, lower, len(omitted), width


def native_word(printed, bit_budget, *, period=None, pivots=None):
    """Recover the original roles in either microscopic print and return its scored word."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    model = ExteriorComponents(source)
    if pivots is not None:
        if period is not None or set(pivots) != {abs(mapping[p]) for p in model.pivots}:
            raise ValueError("a fixed-pivot completion takes precisely the physical pivot names")
        if any(b not in (0, 1) for b in pivots.values()):
            raise ValueError("physical pivot values must be bits")
        recovered = {p: pivots[abs(mapping[p])] ^ (mapping[p] < 0) for p in model.pivots}
        cost, bits = model.complete_pivots(recovered, bit_budget)
        lower, removed, width = cost, 0, max(map(len, model.sites.values()), default=0)
    elif period is None:
        cost, bits, width = model.solve(bit_budget)
        lower, removed = cost, 0
    else:
        cost, bits, lower, removed, width = model.planar_word(period, bit_budget)
    word = _physical_word(printed, source, decorated, mapping, bits, cost)
    return cost, word, (len(source), lower, removed, width)
