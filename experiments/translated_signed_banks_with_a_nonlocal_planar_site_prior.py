"""Fixed signed row banks and exact translated responses with a public nonlocal planar prior."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm

import networkx as nx

from cubic_fourier_accuracy import walsh
from planar_cold_responses_on_hidden_sixty_site_stars import PlanePairLaw, pair


def four_star_carrier(source):
    """Give each named balanced 60-slot star two physical pivots of either parity sign."""
    stars = defaultdict(list)
    exterior = set()
    for pivot, left, right in source:
        if not pivot or not left or not right:
            raise ValueError("physical literals have nonzero names")
        stars[abs(pivot)].append((pivot, left, right))
        exterior.update((abs(left), abs(right)))
    if not stars or exterior.intersection(stars):
        raise ValueError("the named pivot and exterior roles must be disjoint")
    fresh = max(exterior | stars.keys()) + 1
    carrier = []
    for star in stars.values():
        sites = {abs(v) for _, a, b in star for v in (a, b)}
        if len(star) != 30 or len(sites) != 60 or sum(p > 0 for p, _, _ in star) != 15:
            raise ValueError("a source pivot needs fifteen rows per bank and sixty distinct sites")
        for opposite in (False, True):
            for orientation in (1, -1):
                for index, (pivot, left, right) in enumerate(star):
                    marked = -left if opposite and index == 0 else left
                    carrier.append((fresh if pivot > 0 else -fresh,
                                    orientation*marked, orientation*right))
                fresh += 1
    return carrier


class ComplementRowCarrier:
    """Select actual pivot addresses of the requested signs on one prepared carrier."""

    def __init__(self, physical_scopes, physical_target):
        self.banks = defaultdict(list)
        for address, scope in enumerate(physical_scopes):
            self.banks[scope, (physical_target >> address) & 1].append(address)

    def select(self, records, toggles):
        if toggles < 0 or toggles.bit_length() > len(records):
            raise ValueError("one translation bit is allowed per logical row")
        used = Counter()
        addresses = []
        for i, (scope, sign) in enumerate(records):
            if sign not in (0, 1):
                raise ValueError("a row sign must be a bit")
            key = scope, sign ^ ((toggles >> i) & 1)
            choices = self.banks.get(key, ())
            if used[key] >= len(choices):
                raise ValueError("the fixed carrier has too few physical pivots of the requested sign")
            addresses.append(choices[used[key]])
            used[key] += 1
        return addresses


class PlanarPriorRows:
    """Read and sample a planar spin graph tilted by a table on supplied bundle parities."""

    def __init__(self, records, features, table, weight, *, row_weights=None):
        self.records = tuple(records)
        self.plane = PlanePairLaw([e for e, _ in self.records], self.records, weight, row_weights=row_weights)
        if not self.plane.graph or not nx.is_connected(self.plane.graph):
            raise ValueError("the physical quotient must be a nonempty connected plane graph")
        self.features = tuple(frozenset(feature) for feature in features)
        if any(not sites <= self.plane.graph.nodes for sites in self.features):
            raise ValueError("all prior parities must use named bundles")
        if len(table) != 1 << len(self.features) or min(table) < 0:
            raise ValueError("a nonnegative prior table must cover every feature profile")
        rational = list(map(Fraction, table))
        denominator = lcm(*(v.denominator for v in rational))
        self.table = [int(v*denominator) for v in rational]
        coefficients = walsh(self.table)
        marks = [frozenset()]
        for feature in self.features:
            marks += [sites ^ feature for sites in marks]
        self.characters = [(sites, v) for sites, v in zip(marks, coefficients, strict=True) if v]
        self.total = self.mass({})
        if self.total <= 0:
            raise ValueError("the hot prior gives zero weight to every attainable site profile")

    def mass(self, pins):
        numerator = sum(v*self.plane.character_mass(sites, pins)
                        for sites, v in self.characters)
        mass, remainder = divmod(numerator, len(self.table))
        if remainder or mass < 0:
            raise ArithmeticError("the parity-table contraction must give nonnegative integral mass")
        return mass

    def miss(self, address):
        edge, sign = self.records[address]
        return Fraction(self.mass({pair(*edge): 1 ^ sign}), self.total)

    def hot_weight(self, spins):
        profile = sum((sum(spins[v] for v in sites) % 2) << j
                      for j, sites in enumerate(self.features))
        return self.table[profile]

    def sample(self, rng):
        root = min(self.plane.graph)
        relative, pins, total = {root: 0}, {}, self.total
        for a, b in nx.bfs_edges(self.plane.graph, root):
            edge = pair(a, b)
            with_one = self.mass(pins | {edge: 1})
            bit = int(rng.randrange(total) < with_one)
            pins[edge] = bit
            total = with_one if bit else total - with_one
            relative[b] = relative[a] ^ bit
        reverse = {v: 1 ^ bit for v, bit in relative.items()}
        first, second = self.hot_weight(relative), self.hot_weight(reverse)
        return relative if rng.randrange(first + second) < first else reverse
