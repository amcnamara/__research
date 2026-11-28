"""Exact full physical sampling by summing a bounded-width rational approximation on parity cycles."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, prod
from random import SystemRandom
from types import SimpleNamespace

from dispersed_incidence_blocks import bit_union, elimination_order, subwords
from exact_padded_old_transfer import allowed, odds_coin
from known_parent_xor_gas import WeightedGas, chart_selector
from passive_packet_perfect_sample import coin, weighted_index
from sampling_bounded_opposition_cycles import from_opposition_cycle_clauses
from truncating_physical_cycle_scores import connected_supports, support_log_terms


def rational_factor(x, bits):
    """Approximate a small signed log factor by a positive dyadic with absolute error below two ulps."""
    x = F(x)
    if abs(x) > F(1, 2) or bits < 4:
        raise ValueError("expected a bounded local log factor and positive precision")
    if not x:
        return F(1)
    current = total = F(1)
    for j in range(1, bits+2):
        current *= x/j
        total += current
    unit = 1 << bits
    return F((unit*total)//1, unit)


class BinaryFactorLaw:
    """Positive binary tables with an exact elimination backtrace for the supplied bit order."""
    def __init__(self, variables, factors, order=None):
        self.tables = [(mask, dict(values)) for mask, values in factors]
        bits = [1 << i for i in variables]
        if len(set(bits)) != len(bits):
            raise ValueError("repeated free cycle")
        free = bit_union(bits)
        if any(mask & ~free or set(values) != set(subwords(mask)) or min(values.values()) <= 0
               for mask, values in self.tables):
            raise ValueError("each positive table must cover its entire free scope")
        if order is None:
            sequence = elimination_order([mask for mask, _ in self.tables]+bits)
        else:
            sequence = [1 << i for i in order]
            if sorted(sequence) != sorted(bits):
                raise ValueError("the elimination order must contain each free cycle once")
        pending = list(self.tables)
        self.trace, self.peak = [], 0
        for v in sequence:
            joint = [(m, t) for m, t in pending if m & v]
            pending = [(m, t) for m, t in pending if not m & v]
            scope = bit_union(m for m, _ in joint) & ~v
            self.peak = max(self.peak, 1+scope.bit_count())
            mass, one = {}, {}
            for previous in subwords(scope):
                lo = prod(t[previous & m] for m, t in joint)
                hi = prod(t[(previous|v) & m] for m, t in joint)
                mass[previous] = lo+hi
                one[previous] = F(hi, lo+hi)
            pending.append((scope, mass))
            self.trace.append((v, scope, one))
        self.total = prod(t[0] for m, t in pending)
        assert all(m == 0 for m, _ in pending)

    def weight(self, flags):
        return prod(t[flags & m] for m, t in self.tables)

    def sample(self, rng):
        flags = 0
        for v, scope, one in reversed(self.trace):
            if coin(one[flags & scope], rng):
                flags |= v
        return flags

    def pinned_total(self, coordinate, value):
        bit = 1 << coordinate
        order = [v.bit_length()-1 for v, _, _ in self.trace]
        if coordinate not in order or value not in (0, 1):
            raise ValueError("choose a free binary coordinate")
        factors = [(m & ~bit, {f: t[(f | (bit*value)) & m] for f in subwords(m & ~bit)})
                   for m, t in self.tables]
        order.remove(coordinate)
        return BinaryFactorLaw(order, factors, order).total


def cooling_depth(total_rate, closed_rate):
    if not 0 < closed_rate <= F(1, 64):
        raise ValueError("the fixed-word host must certify the original closed rate bound")
    depth, tail = 0, 8*total_rate
    while tail > F(1, 16):
        depth += 1
        tail *= 16*closed_rate
    return depth


def component_coin(gas, marked, rng):
    pending = set(marked)
    while pending:
        queue = [pending.pop()]
        for u in queue:
            found = pending & gas.ports[u]
            queue.extend(found)
            pending.difference_update(found)
        if not gas.thin(frozenset(queue), rng):
            return False
    return True


def cap_acceptor(stage, phase, gas, envelope):
    """Prepare a coin of probability canonical chart mass divided by a rational envelope."""
    if sum(gas.rates) <= F(1, 2):
        probabilities = [r/(1+r) for r in gas.rates]
        factor = F(prod(1+r for r in gas.rates), envelope)
        def accept(rng):
            if not coin(factor, rng):
                return False
            marked = frozenset(v for v, p in enumerate(probabilities) if coin(p, rng))
            tau, _ = stage.base.objects(phase, marked)
            return phase == int(2*sum(tau) > len(tau)) and component_coin(gas, marked, rng)
        return accept
    empty = SimpleNamespace(host=frozenset())
    choose = chart_selector((gas, empty), (F(1), envelope))
    def accept(rng):
        return odds_coin(lambda: choose(rng) == 0, rng) and allowed(stage, phase, gas, rng)
    return accept


class LinkedCycleLaw:
    def __init__(self, path, *, parity_pins=None, order=None, min_depth=0):
        st = path.local.stage
        self.path = path
        pins = path.cycle_pins({} if parity_pins is None else parity_pins)
        if pins is None:
            raise ValueError("inconsistent path-parity observations on the same cycle")
        if type(min_depth) is not int or min_depth < 0:
            raise ValueError("minimum Taylor depth must be a nonnegative integer")
        free = [j for j in range(len(path.generators)) if j not in pins]
        self.pins = pins
        self.baseline = sum(b << j for j, b in pins.items())
        free_mask = sum(1 << j for j in free)
        self.rates = path.rates
        self.ports = tuple(st.port(v) for v in range(len(self.rates)))
        zeta = max(sum(self.rates[u] for u in ns | {v}) for v, ns in enumerate(self.ports))
        self.total_rate = sum(self.rates)
        self.depth = max(min_depth, cooling_depth(self.total_rate, zeta))
        reads = [0]*len(self.ports)
        for e in path.coordinate:
            label, _ = path.coordinate[e]
            for v in st.zones[e]:
                reads[v] |= (1 << label) & free_mask
        host = frozenset(range(len(self.ports)))
        terms = [(c, bit_union(reads[v] for v in c))
                 for c in connected_supports(self.ports, host, self.depth)]
        self.term_count = len(terms)
        self.scopes = frozenset(m for _, m in terms)
        bits = (256*max(1, len(terms))).bit_length()
        self.charts = []
        if order is not None:
            order = tuple(order)
        for b in (0, 1):
            @lru_cache(maxsize=16)
            def local_terms(flags):
                stage = path.fixed(path.raw_word(self.baseline|flags))
                return support_log_terms(self.ports, lambda c: stage.activity(b, c), self.depth)
            grouped = {}
            for component, scope in terms:
                if scope not in grouped:
                    grouped[scope] = {f: F(1) for f in subwords(scope)}
                for flags in grouped[scope]:
                    log_value = sum(local_terms(flags)(component))
                    grouped[scope][flags] *= rational_factor(log_value, bits)
            self.charts.append(BinaryFactorLaw(free, grouped.items(), order))
        self.weights = tuple(path.references[b]*law.total for b, law in enumerate(self.charts))
        self.surrogate_mass = sum(self.weights)
        self.acceptor = lru_cache(maxsize=16)(self._acceptor)

    def parity_probability(self, site):
        """Deterministic rational approximation to one physical parity, with absolute error below 1/8."""
        coordinate, offset = self.path.coordinate[site]
        if coordinate in self.pins:
            return F(offset ^ self.pins[coordinate])
        weights = [r*chart.pinned_total(coordinate, 1 ^ offset) for r, chart in zip(self.path.references, self.charts)]
        return F(sum(weights), self.surrogate_mass)

    def _acceptor(self, phase, flags):
        path = self.path
        stage = path.fixed(path.raw_word(flags))
        gas = WeightedGas(self.ports, self.rates, lambda c: stage.activity(phase, c),
                          lambda c, rng: stage.trial(phase, c, rng, selector_rate=self.rates[0]) is not None)
        return cap_acceptor(stage, phase, gas, 8*self.charts[phase].weight(flags))

    def attempt(self, rng):
        b = weighted_index(self.weights, rng)
        flags = self.charts[b].sample(rng)|self.baseline
        return flags if self.acceptor(b, flags)(rng) else None

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        while (flags := self.attempt(rng)) is None:
            pass
        stage = self.path.fixed(self.path.raw_word(flags))
        parents, full = stage.prepare_full_sampler()(rng)
        return self.path.local.body.named_draw(parents, full)

    def estimate_mass(self, tolerance, failure, rng=None):
        tolerance, failure = F(tolerance), F(failure)
        if not 0 < tolerance <= 1 or not 0 < failure < 1:
            raise ValueError("choose positive relative tolerance and failure probability")
        rng = SystemRandom() if rng is None else rng
        ratio = F(2, failure)
        bits = max(1, ratio.numerator.bit_length()-ratio.denominator.bit_length()+1)
        trials = ceil(96*bits/tolerance**2)
        hits = sum(self.attempt(rng) is not None for _ in range(trials))
        return self.path.local.stage.scale*8*self.surrogate_mass*F(hits, trials)


def from_linked_cycle_clauses(clauses, spacer, demand_after, first, last, *, parent_pins=None, parity_pins=None,
                              order=None, min_depth=0, demand_step=None):
    path = from_opposition_cycle_clauses(clauses, spacer, demand_after, first, last, parent_pins,
                                        cutoff=0, demand_step=demand_step)
    return LinkedCycleLaw(path, parity_pins=parity_pins, order=order, min_depth=min_depth)
