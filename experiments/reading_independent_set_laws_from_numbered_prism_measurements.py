"""Read the hard-core graph, its activities and a complete measured exterior from signed prism data."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

import networkx as nx

from binary_features_in_the_measured_planar_sat_reference import TWIN_PAIRS
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from independent_sets_in_binary_measured_planar_sat_prisms import ReceivedJointFeatures
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber


class PrismConflictLaw(ReceivedJointFeatures):
    """Derive a shore and signed occupation bits from local costs, and fugacities from fill counts."""

    def __init__(self, law, columns, target):
        super().__init__(law, columns, target)
        old_graph = nx.MultiGraph()
        old_graph.add_nodes_from(range(law.n))
        old_graph.add_edges_from(law.ends)
        if (not nx.is_connected(old_graph) or not nx.is_bipartite(old_graph)
                or any(degree != 3 for _, degree in old_graph.degree)):
            raise ValueError("expected a connected cubic bipartite old source")
        self.group_of = {}
        self.size = 0
        for free, members in self.groups:
            for feature, offset in members:
                self.group_of[feature] = (self.size if free else None, offset)
            self.size += int(free)
        self.twins = []
        twin_counts = Counter()
        for j, (marker, ids) in enumerate(self.blocks):
            bits = [marker[a] for a, _ in TWIN_PAIRS if marker[a]]
            if len(bits) > 1:
                raise ValueError("each identified edge may measure only one twin parity")
            twin = bits[0] if bits else 0
            self.twins.append(twin)
            if twin:
                twin_counts[self.group_of[ids[twin.bit_length()-1]]] += 1
            for state, (table, _) in enumerate(self.tables[j]):
                for sector, (cost, _) in table.items():
                    if cost < -5 + int(state == 3) + bool(sector & twin):
                        raise ValueError("a local table violates the claimed energy floor")
        fixed = twin_counts[None, 1]
        for g in range(self.size):
            if twin_counts[g, 0] != twin_counts[g, 1]:
                raise ValueError("the total measured twin energy depends on a free component")
            fixed += twin_counts[g, 0]
        self.floor = -5*len(law.ends) - law.n//2 + fixed
        color = nx.bipartite.color(old_graph)
        surviving = []
        for side in (0, 1):
            old = sum(1 << v for v in old_graph if color[v] == side)
            factors = self.shore_factors(old)
            if all(ways for _, ways in factors):
                surviving.append((old, factors))
        if len(surviving) != 1:
            raise ValueError("expected exactly one shore without a locally impossible edge")
        self.old, factors = surviving[0]
        self.graph = nx.Graph()
        self.graph.add_nodes_from(range(self.size))
        self.occupied = {}
        for sites, ways in factors:
            unavailable = set(product((0, 1), repeat=len(sites))) - ways.keys()
            if not unavailable:
                continue
            if len(sites) != 2 or len(unavailable) != 1:
                raise ValueError("a surviving factor is not a single pair conflict")
            bad, = unavailable
            for v, bit in zip(sites, bad, strict=True):
                if self.occupied.setdefault(v, bit) != bit:
                    raise ValueError("incompatible occupation signs at a common vertex")
            self.graph.add_edge(*sites)
        # Isolates use the smaller received feature coordinate as their zero phase.
        self.occupied = tuple(self.occupied.get(v, 1) for v in self.graph)
        self.activity = [Fraction(1) for _ in self.graph]
        self.constant = 1
        for sites, ways in factors:
            empty = tuple(1 ^ self.occupied[v] for v in sites)
            baseline = ways[empty]
            self.constant *= baseline
            ratios = []
            for j, v in enumerate(sites):
                one = list(empty)
                one[j] ^= 1
                ratio = Fraction(ways[tuple(one)], baseline)
                self.activity[v] *= ratio
                ratios.append(ratio)
            for choice, weight in ways.items():
                predicted = baseline*prod(r for r, a, b in zip(ratios, choice, empty, strict=True) if a != b)
                if predicted != weight:
                    raise ValueError("positive local multiplicities contain a pair interaction")
        self.activity = tuple(self.activity)

    def sector(self, ids, phases):
        sector = 0
        for j, feature in enumerate(ids):
            group, offset = self.group_of[feature]
            bit = offset if group is None else offset ^ phases[group]
            sector |= bit << j
        return sector

    def shore_factors(self, old):
        factors = []
        for j, ((u, v), (_, ids)) in enumerate(zip(self.law.ends, self.blocks, strict=True)):
            sites = tuple(sorted({self.group_of[f][0] for f in ids} - {None}))
            if len(sites) > 2:
                raise ValueError("three-component edge")
            state = 2*((old >> u) & 1) + ((old >> v) & 1)
            table = self.tables[j][state][0]
            ways = {}
            for choice in product((0, 1), repeat=len(sites)):
                sector = self.sector(ids, dict(zip(sites, choice, strict=True)))
                cost, count = table[sector]
                if cost == -5 + bool(sector & self.twins[j]):
                    ways[choice] = count
            factors.append((sites, ways))
        return factors

    def fill(self, chosen, rng):
        if not chosen <= self.graph.nodes or any(u in chosen and v in chosen for u, v in self.graph.edges):
            raise ValueError("the proposed occupation is not independent")
        phases = tuple(bit if v in chosen else 1 ^ bit for v, bit in enumerate(self.occupied))
        word = self.old
        for j, ((u, v), (_, ids)) in enumerate(zip(self.law.ends, self.blocks, strict=True)):
            state = 2*((self.old >> u) & 1) + ((self.old >> v) & 1)
            fills = self.tables[j][state][1][self.sector(ids, phases)]
            word |= rng.choice(fills) << (self.law.n + 12*j)
        return word


class UnitHardCore:
    """Certified truncated occupation ratios for induced subgraphs, using an ordered neighbor recursion."""

    def __init__(self, graph, activity):
        if any(x != 1 for x in activity) or any(d > 5 for _, d in graph.degree):
            raise ValueError("the unit-activity degree-five sampler does not cover these measured weights")
        self.adj = tuple(sum(1 << w for w in graph.neighbors(v)) for v in range(len(graph)))
        self.full = (1 << len(graph)) - 1
        self.stats = Counter()

    def probability(self, mask, v, tolerance, *, coin=None):
        """Enclose the true conditional marginal, optionally stopping when a common coin is decided."""
        if not mask & (1 << v) or not 0 < tolerance < 1:
            raise ValueError("expected a live vertex and a tolerance in (0,1)")
        for depth in range(mask.bit_count()+1):
            scale = 1 << ((1 // tolerance + 1).bit_length() + 3*(depth+1)+3)
            @cache
            def tree(active, vertex, remaining):
                branches = self.adj[vertex] & active
                if not branches:
                    return scale, scale
                if not remaining:
                    return scale >> branches.bit_count(), scale
                active ^= 1 << vertex
                num, lower_den, upper_den = scale, 1, 1
                while branches:
                    bit = branches & -branches
                    lower, upper = tree(active, bit.bit_length()-1, remaining-1)
                    num *= scale
                    lower_den *= scale + upper
                    upper_den *= scale + lower
                    active ^= bit
                    branches ^= bit
                return num // lower_den, -(-num // upper_den)
            low, high = tree(mask, v, depth)
            self.stats["subproblems"] += tree.cache_info().misses
            tree.cache_clear()
            self.stats["max depth"] = max(self.stats["max depth"], depth)
            lo, hi = Fraction(low, scale+low), Fraction(high, scale+high)
            if hi-lo <= tolerance or (coin is not None and (coin < lo or coin >= hi)):
                return lo, hi
        raise ArithmeticError("the finite ordered recursion did not reach the requested precision")

    def draw(self, rng, tolerance):
        mask = self.full
        chosen = set()
        grid = 1 << ((1 // tolerance + 1).bit_length()+1)
        while mask:
            bit = mask & -mask
            v = bit.bit_length()-1
            coin = Fraction(2*rng.randrange(grid)+1, 2*grid)
            lo, hi = self.probability(mask, v, tolerance, coin=coin)
            if 2*coin < lo+hi:
                chosen.add(v)
                mask &= ~self.adj[v]
            mask ^= bit
        return frozenset(chosen)

    def partition(self, tolerance):
        """Reciprocal of the empty-set probability by self-reduction at the actual recovered vertices."""
        mask, value = self.full, Fraction(1)
        while mask:
            bit = mask & -mask
            lo, hi = self.probability(mask, bit.bit_length()-1, tolerance)
            value /= 1-(lo+hi)/2
            mask ^= bit
        return value


class MeasuredIndependentSetReference:
    """Sample the named positive-temperature word using only its numbered receiver, pins and observations."""

    def __init__(self, reader, pins, observations, *, weight=None, sampler_factory=UnitHardCore):
        frame = reader.read_pins(pins)
        ref = reader.condition(frame) if weight is None else reader.condition(frame, weight)
        if ref.field:
            raise ValueError("the zero-field certificate is required before forming a ground law")
        self.fiber = NamedParityFiber(reader.native, ref, observations)
        self.model = PrismConflictLaw(ref.spins, self.fiber.columns, self.fiber.target)
        self.hard_core = sampler_factory(self.model.graph, self.model.activity)
        self.tail_envelope = self.fiber.logical_count * ref.spins.q
        if self.tail_envelope > 1:
            raise ValueError("the registered cold-tail bound is required for polynomial sampling")

    def draw(self, rng, epsilon=Fraction(1, 64)):
        epsilon = Fraction(epsilon)
        if not 0 < epsilon < 1:
            raise ValueError("expected total variation tolerance in (0,1)")
        model, q = self.model, self.model.law.q
        delta = epsilon / (32*max(1, model.size))
        if 2*self.tail_envelope > epsilon*model.constant:
            ground = model.constant*self.hard_core.partition(delta)
            ground_probability = ground / (ground+self.tail_envelope)
            while rng.randrange(ground_probability.denominator) >= ground_probability.numerator:
                logical = self.fiber.uniform_logical(rng)
                gap = model.law.energy(logical)-model.floor
                if gap < 0:
                    raise ArithmeticError("a feasible spin word is below the certified floor")
                if gap:
                    accept = q**(gap-1)
                    if rng.randrange(accept.denominator) < accept.numerator:
                        return self.fiber.lift(logical, rng)
        chosen = self.hard_core.draw(rng, delta)
        return self.fiber.lift(model.fill(chosen, rng), rng)


def draw_numbered_independent_set(printed, pins, observations, rng, epsilon=Fraction(1, 64), *, weight=None):
    reader = NumberedFewFieldSAT(printed)
    sample = MeasuredIndependentSetReference(reader, pins, observations, weight=weight).draw(rng, epsilon)
    return reader.native.complete(sample)
