"""Optimize uniform two-component transports and decode a single named pivot word."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb

import networkx as nx

from descending_crossed_pairs_on_the_named_exterior import integer_minimum
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from packing_extreme_pivot_profiles import H0
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def binomial_weights(n):
    return [comb(n, k) * 3 ** (n - k) for k in range(n + 1)]


# Mixed differences of the unnormalized pivot loss, with denominator 4**28.
OPPOSITE = sum(t * t for t in binomial_weights(14))
SAME = -sum(a * b for a, b in zip(binomial_weights(13), binomial_weights(15)[1:]))


def local_corner(positions, row):
    a, b = row[1:]
    first, second = 1 << positions[abs(a)], 1 << positions[abs(b)]
    return first | second, (first if a < 0 else 0) | (second if b < 0 else 0)


def minimum_uniform_atoms(cost):
    """Return equally likely pairs with uniform marginals and minimum integer cost."""
    left, right = len(cost), len(cost[0])
    size = max(left, right)
    if size % left or size % right or any(len(row) != right for row in cost):
        raise ValueError("word alphabet sizes must divide the larger alphabet")
    graph = nx.Graph()
    for i in range(size):
        for j in range(size):
            graph.add_edge(i, size + j, weight=-cost[i % left][j % right])
    matching = nx.max_weight_matching(graph, maxcardinality=True)
    if len(matching) != size:
        raise ArithmeticError("incomplete assignment on the duplicated uniform alphabets")
    return tuple(sorted((min(i, j) % left, (max(i, j) - size) % right) for i, j in matching))


@dataclass
class PairPlan:
    sites: tuple
    atoms: tuple
    joint: dict
    gain: Fraction

    def word(self, atom):
        return {v: (bits >> j) & 1 for sites, bits in zip(self.sites, atom)
                for j, v in enumerate(sites)}


def solve_pair(sites, contacts):
    """contacts[p] contains one received signed row from each component."""
    left, right = sites
    loc = [{v: i for i, v in enumerate(group)} for group in sites]
    corners = {}
    tariffs = Counter()
    coefficient_sum = 0
    for p, (a, b) in contacts.items():
        corners[p] = local_corner(loc[0], a), local_corner(loc[1], b)
        coefficient = OPPOSITE if a[0] * b[0] < 0 else SAME
        tariffs[corners[p]] += coefficient
        coefficient_sum += coefficient
    table = [[0] * (1 << len(right)) for _ in range(1 << len(left))]
    for ((ma, va), (mb, vb)), coefficient in tariffs.items():
        ys = [y for y in range(len(table[0])) if y & mb == vb]
        for x, row in enumerate(table):
            if x & ma == va:
                for y in ys:
                    row[y] += coefficient
    atoms = minimum_uniform_atoms(table)
    joint = {p: Fraction(sum(x & ma == va and y & mb == vb for x, y in atoms), len(atoms))
             for p, ((ma, va), (mb, vb)) in corners.items()}
    joint_cost = Fraction(sum(table[x][y] for x, y in atoms), len(atoms))
    gain = (Fraction(coefficient_sum, 16) - joint_cost) / 4 ** 28
    return PairPlan(sites, atoms, joint, gain)


def available_pairs(at, sizes, limit, minimum_contacts):
    """Repeated contacts first. Every matching of the menu hits a star at most once."""
    scopes = defaultdict(list)
    for p, parts in at.items():
        small = sorted(c for c in parts if sizes[c] <= limit)
        for edge in combinations(small, 2):
            scopes[edge].append(p)
    menu = {}
    used = defaultdict(list)
    for edge, pivots in sorted(scopes.items(), key=lambda item: (-len(item[1]), item[0])):
        if len(pivots) < minimum_contacts:
            break
        if any(set(edge).isdisjoint(other) for p in pivots for other in used[p]):
            continue
        menu[edge] = pivots
        for p in pivots:
            used[p].append(edge)
    return menu


class UniformComponentTransports:
    def __init__(self, rows, minimum_contacts=2):
        self.model = ExteriorComponents(rows)
        if minimum_contacts < 1 or not self.model.rows:
            raise ValueError("at least one row and a positive contact threshold are required")
        at = defaultdict(dict)
        self.by_site = defaultdict(set)
        for c, part in self.model.by_component.items():
            for row in part:
                p = abs(row[0])
                if c in at[p]:
                    raise ValueError("the thirty rows must have distinct exterior components")
                at[p][c] = row
                for v in row[1:]:
                    self.by_site[abs(v)].add(p)
        self.at = at
        limit = (len(self.model.rows) + 1).bit_length() - 1
        self.menu = available_pairs(at, {c: len(v) for c, v in self.model.sites.items()},
                                    limit, minimum_contacts)
        table = {}
        graph = nx.Graph()
        for (c, d), pivots in self.menu.items():
            contacts = {p: (at[p][c], at[p][d]) for p in pivots}
            plan = solve_pair((self.model.sites[c], self.model.sites[d]), contacts)
            if plan.gain > 0:
                table[c, d] = plan
        scale = max([16] + [len(plan.atoms) for plan in table.values()]) * 4 ** 28
        for (c, d), plan in table.items():
            weight = scale * plan.gain
            assert weight.denominator == 1
            graph.add_edge(c, d, weight=weight.numerator)
        edges = sorted(tuple(sorted(e)) for e in nx.max_weight_matching(graph))
        self.plans = {edge: table[edge] for edge in edges}
        self.special = {}
        for (c, d), plan in self.plans.items():
            for p, joint in plan.joint.items():
                if p in self.special:
                    raise ArithmeticError("two selected pairs hit the same star")
                self.special[p] = (c, d, joint)
        self.expected = len(self.model.rows) * H0 - sum(plan.gain for plan in self.plans.values())
        self.scale = max([16] + [len(plan.atoms) for plan in self.plans.values()])

    def price(self, p, fixed):
        """Conditional raw loss times 4**30 * scale; selected pairs are fixed atomically."""
        banks = [[], []]
        special = self.special.get(p)
        if special and abs(self.at[p][special[0]][1]) in fixed:
            special = None
        slots = []
        for c, (signed, a, b) in self.at[p].items():
            quarter = 4
            for v in (a, b):
                if abs(v) not in fixed:
                    quarter //= 2
                elif fixed[abs(v)] != int(v < 0):
                    quarter = 0
            bank = banks[signed < 0]
            if special and c in special[:2]:
                slots.append((bank, len(bank)))
            bank.append(quarter)

        def value():
            return integer_minimum(tuple(sorted(banks[0])), tuple(sorted(banks[1])))

        base = self.scale * value()
        if special is None:
            return base
        (first, i), (second, j) = slots
        prices = []
        for left, right in ((0, 0), (0, 4), (4, 0), (4, 4)):
            first[i], second[j] = left, right
            prices.append(value())
        mixed = prices[0] - prices[1] - prices[2] + prices[3]
        correction = self.scale * (special[2] - Fraction(1, 16))
        assert correction.denominator == 1
        return base + correction.numerator * mixed

    def word(self):
        fixed = {}
        scale = 4 ** 30 * self.scale
        if sum(self.price(p, fixed) for p in self.at) != self.expected * scale:
            raise ArithmeticError("transport tariff disagrees with the full pivot law")

        def choose(states, touched):
            best = None
            for state in states:
                fixed.update(state)
                cost = sum(self.price(p, fixed) for p in touched)
                if best is None or cost < best[0]:
                    best = cost, state
            fixed.update(best[1])

        for plan in self.plans.values():
            touched = set().union(*(self.by_site[v] for sites in plan.sites for v in sites))
            choose((plan.word(atom) for atom in plan.atoms), touched)
        for v, touched in sorted(self.by_site.items()):
            if v not in fixed:
                choose(({v: 0}, {v: 1}), touched)
        word = optimal_word(self.model.rows, fixed)
        score = sum(all(word[abs(v)] == (v < 0) for v in row) for row in self.model.rows)
        if score > self.expected or score * scale != sum(self.price(p, fixed) for p in self.at):
            raise ArithmeticError("decoded word disagrees with its literal conditional price")
        return score, word


def physical_transport_word(printed):
    printed = tuple(map(tuple, printed))
    source, decorated, mapping = recover_printed_junctions(printed)
    law = UniformComponentTransports(source)
    score, raw = law.word()
    return score, _physical_word(printed, source, decorated, mapping, raw, score), law
