"""Deterministic full physical scores for hard parity blocks and positive crossing tables."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod

from affine_physical_xor_path import sites
from deterministic_matching_tilt_scores import components
from known_parent_xor_gas import BITS, WeightedGas, chart_factors
from passive_packet_perfect_sample import weighted_index


class CrossingHost:
    """Join physical supports and optional predicate marks that read a common hard block."""

    def __init__(self, physical_ports, physical_rates, physical_reads, crossing_reads):
        self.physical_ports = tuple(physical_ports)
        self.physical_rates = tuple(physical_rates)
        self.physical_count = len(physical_ports)
        self.reads = tuple(physical_reads)+tuple(crossing_reads)
        zones = {}
        for v, scope in enumerate(self.reads):
            for block in scope:
                zones.setdefault(block, set()).add(v)
        self.ports = []
        self.rate_limit = None
        for v, scope in enumerate(self.reads):
            neighbors = set(self.physical_ports[v]) if v < self.physical_count else set()
            for block in scope:
                neighbors.update(zones[block])
            neighbors.add(v)
            mass = sum(self.physical_rates[u] for u in neighbors if u < self.physical_count)
            marks = sum(u >= self.physical_count for u in neighbors)
            if mass > F(1, 8):
                raise ValueError("the enlarged physical neighborhood exceeds the insertion bound")
            if marks:
                limit = (F(1, 8)-mass)/marks
                self.rate_limit = limit if self.rate_limit is None else min(limit, self.rate_limit)
            self.ports.append(frozenset(neighbors-{v}))
        self.ports = tuple(self.ports)

    def minimum_eta(self):
        return F(0) if self.rate_limit is None else 1/(1+self.rate_limit)

    def split(self, support):
        physical = (v for v in support if v < self.physical_count)
        natives = tuple(components(physical, self.physical_ports))
        marks = tuple(v-self.physical_count for v in support if v >= self.physical_count)
        touched = tuple(sorted({block for v in support for block in self.reads[v]}))
        return natives, marks, touched


def conditioned_gas(host, domains, masks, weights, predicates, mark_rate, component_weight, component_trial):
    """Average original physical components and predicate marks over independent hard patterns."""
    totals = tuple(map(sum, weights))
    fallback = sum(options[0] for options in domains)
    rates = host.physical_rates+(mark_rate,)*len(predicates)

    def local(support):
        physical, marks, touched = host.split(support)
        fixed = fallback & ~sum(masks[h] for h in touched)
        tests = tuple(predicates[m] for m in marks)
        return physical, tests, touched, fixed

    def activity(support):
        physical, predicates, touched, fixed = local(support)
        total = F(0)
        for indices in product(*(range(len(domains[h])) for h in touched)):
            word = fixed | sum(domains[h][j] for h, j in zip(touched, indices))
            if any((word & mask) not in allowed for mask, allowed in predicates):
                continue
            weight = prod(weights[h][j] for h, j in zip(touched, indices))
            if physical:
                weight *= prod(component_weight(c, word) for c in physical)
            total += weight
        return mark_rate**len(predicates)*total/prod(totals[h] for h in touched)

    def thin(support, rng):
        physical, predicates, touched, fixed = local(support)
        word = fixed | sum(domains[h][weighted_index(weights[h], rng)] for h in touched)
        if any((word & mask) not in allowed for mask, allowed in predicates):
            return False
        return all(component_trial(c, word, rng) for c in physical)

    return WeightedGas(host.ports, rates, activity, thin)


class WarmCrossingScores:
    """Use with HardRoundPath, including the decoded physical parent pins."""

    def __init__(self, path):
        self.path = path
        self._stage = lru_cache(maxsize=max(4, 4*len(path.edges)))(path.individual)
        self.base = self._stage(0)
        native = self.base.gas(1)
        block_at = {i: block for block, scope in enumerate(path.blocks) for i in scope}
        self.masks = tuple(sum(1 << i for i in scope) for scope in path.blocks)
        self.patterns = tuple(tuple(sum(b << i for b, i in zip(z, scope)) for z in options)
                              for scope, options in zip(path.blocks, path.patterns))
        physical_reads = [frozenset(block_at[i] for i in group if i < len(path.edges)) for group in self.base.at]
        self.eta = path.rounds.eta
        # An everywhere-failed table is a known constant. An everywhere-preferred table has weight one.
        self.constant = self.eta**sum(len(allowed) < 1 << mask.bit_count() for mask, allowed in path.rounds.tables)
        self.predicates = tuple((mask, allowed) for mask, allowed in path.rounds.tables
                                if self.eta < 1 and 0 < len(allowed) < 1 << mask.bit_count())
        read_sets = [frozenset(block_at[i] for i in sites(mask)) for mask, _ in self.predicates]
        self.host = CrossingHost(native.ports, native.rates, physical_reads, read_sets)
        self.mark_rate = (1-self.eta)/self.eta
        if self.eta < self.host.minimum_eta():
            raise ValueError("the crossing rate exceeds the weighted-neighborhood certificate")

    def domains(self, pins):
        pins = {} if pins is None else dict(pins)
        if any(i not in range(len(self.path.edges)) or bit not in BITS for i, bit in pins.items()):
            raise ValueError("invalid parity pins")
        mask = sum(1 << i for i in pins)
        word = sum(bit << i for i, bit in pins.items())
        return tuple(tuple(v for v in options if (v ^ word) & mask & owned == 0)
                     for options, owned in zip(self.patterns, self.masks))

    def chart(self, b, domains):
        lam = self.base.base.penalty
        p = 2*lam/(1+lam)**2 if b else lam/(1+lam)
        odd = (1-(1-2*p)**self.path.copies)/2
        odds = odd/(1-odd)
        weights = tuple(tuple(odds**v.bit_count() for v in options) for options in domains)
        totals = tuple(map(sum, weights))
        prefactor = self.constant*self.base.source.reference(b)*(1-odd)**len(self.path.edges)*prod(totals)
        gas = conditioned_gas(self.host, domains, self.masks, weights, self.predicates, self.mark_rate,
                              lambda component, z: self._stage(z).activity(b, component),
                              lambda component, z, rng: self._stage(z).trial(b, component, rng) is not None)
        return prefactor, gas

    def count_interval(self, epsilon, pins=None):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative precision must lie in (0, 1]")
        domains = self.domains(pins)
        if not all(domains):
            return F(0), F(0)
        selectors = self.base.base.n
        if selectors > 1 and epsilon < F(4, 1 << selectors):
            total = sum(self.path.exact_mass(sum(z)) for z in product(*domains))
            return total, total
        lower = upper = F(0)
        for b in BITS:
            reference, gas = self.chart(b, domains)
            lo = hi = reference
            for _, _, left, right in chart_factors(gas, epsilon/(8*len(gas.host))):
                lo *= left
                hi *= right
            lower += lo
            upper += hi
        keep = 1 if selectors == 1 else 1-F(1, 1 << selectors)
        return self.base.scale*keep*lower, self.base.scale*upper

    def pin_probability(self, pins, epsilon):
        lo, hi = self.count_interval(F(epsilon)/4, pins)
        if not hi:
            return F(0), F(0)
        base_lo, base_hi = self.count_interval(F(epsilon)/4)
        return F(lo, base_hi), min(F(1), F(hi, base_lo))

    def atom_probability(self, parents, completion, epsilon, pins=None):
        weight = self.path.body.stage.atom_weight(parents, completion)
        if not weight:
            return F(0), F(0)
        work = completion[1]
        word = sum((sum(work[g][0] for g in group) % 2) << i for i, group in enumerate(self.base.edge_groups))
        if any((word & mask) not in allowed for mask, allowed in zip(self.masks, self.domains(pins))):
            return F(0), F(0)
        weight *= self.eta**self.path.rounds.failures(word)
        lo, hi = self.count_interval(epsilon, pins)
        return F(weight, hi), min(F(1), F(weight, lo))
