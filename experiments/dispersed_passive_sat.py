"""The original physical SAT ring, conditioned on passive majority, in any letter order."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from random import SystemRandom

from interior_selector_marginal import bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, COLORS, WeightedGas, chart_factors, endpoint_sum
from padded_xor_physical_completion import decode_clamped_body
from passive_packet_perfect_sample import coin, suffixes, weighted_index
from physical_xor_parent_law import open_factor


def raw_identifiers(rows):
    pairs = {tuple(sorted(row)) for row in rows if len(row) == 2}
    selectors = {abs(v) for a, b in pairs if a < 0 < b and (-b, -a) in pairs for v in (a, b)}
    pins = {(-a, b) for a, b in pairs if a < 0 and -a not in selectors and b in selectors}
    pin_names = {x for x, _ in pins}
    used = set()
    for row in rows:
        if len(row) == 2:
            neg, pos = sorted(row)
            if (-neg, pos) in pins:
                continue
        used.update(abs(v) for v in row if abs(v) in pin_names)
    return tuple(sorted(used))


class DispersedPassive:
    @classmethod
    def from_clauses(cls, clauses, spacer, demand_after, raw_pins=None, demand_step=None, *, active_ties=False):
        rows = tuple(map(tuple, clauses))
        raw = raw_identifiers(rows)
        pins = dict(raw_pins or ())
        if not pins.keys() <= set(raw) or any(bit not in BITS for bit in pins.values()):
            raise ValueError("raw pins must name source variables and Boolean values")
        reference = dict.fromkeys(raw, 0) | pins
        body = decode_clamped_body(rows, reference, spacer, demand_after, demand_step=demand_step)
        return cls(rows, body, pins, active_ties)

    def __init__(self, rows, body, raw_pins, active_ties=False):
        self.rows, self.body, self.pins = tuple(rows), body, dict(raw_pins)
        self.active_ties = active_ties
        self.stage = body.stage
        self.ring = ring = self.stage.base
        self.raw_start = ring.n+len(rows)
        pid = {v: j for j, v in enumerate(body.parent_ids)}
        self.raw_reference = tuple(self.pins.get(v, 0) for v in body.parent_ids)
        self.disabled = frozenset(self.raw_start+pid[v] for v in self.pins)
        self.names = tuple(sorted({abs(v) for row in rows for v in row}))
        self.free_names = tuple(v for v in self.names if v not in self.pins)
        self.literals, self.zones = [], []
        incidence = Counter()
        ports = [set() for _ in range(self.raw_start+len(pid))]
        for g, group in enumerate(ring.groups):
            scope = tuple(self.stage.reads[g])
            literals = ()
            if group.kind == "clause":
                gate, = body.work_ids[g]
                head_row = next(rows[j] for j, slot in ring.positions[g] if slot == 3)
                tail_row = next(rows[j] for j, slot in ring.positions[g] if slot == 4)
                head, = (v for v in head_row if abs(v) in pid)
                literals = (head, *(v for v in tail_row if v != -gate))
                scope = tuple({pid[abs(v)] for v in literals})
                incidence.update(scope)
            self.literals.append(tuple((pid[abs(v)], int(v > 0)) for v in literals))
            zone = ring.zones[g] | {self.raw_start+i for i in scope}
            self.zones.append(zone)
            for v in zone:
                ports[v].update(zone-{v})
        self.ports = tuple(map(frozenset, ports))
        self.degree = max(incidence.values(), default=0)
        lam = ring.penalty
        self.raw_rate = 2*lam if 2*self.degree*lam <= 1 else lam*((1+lam)/(1+lam**2))**self.degree
        self.rates = (lam,)*ring.n+(self.stage.theta,)*len(rows)+(self.raw_rate,)*len(pid)
        self.zero = (0,)*ring.n
        self.reference_groups = tuple(
            sum(self.stage.word_table(g, self.group_at(g, self.raw_reference), self.zero, {}, ()))
            for g in range(len(ring.groups)))
        self.reference = prod(self.reference_groups)

    def group_at(self, g, raw):
        group = self.ring.groups[g]
        if group.kind == "clause":
            head, *tail = self.literals[g]
            return replace(group, first=int(raw[head[0]] == head[1]),
                           tail=int(any(raw[i] == value for i, value in tail)))
        if group.kind == "parent":
            i, = self.stage.reads[g]
            return replace(group, parents=(raw[i],))
        return group

    def local(self, support):
        tau = tuple(int(v in support) for v in range(self.ring.n))
        raw = tuple(bit ^ (self.raw_start+i in support) for i, bit in enumerate(self.raw_reference))
        opened = frozenset(v-self.ring.n for v in support if self.ring.n <= v < self.raw_start)
        groups = [g for g, zone in enumerate(self.zones) if not zone.isdisjoint(support)]
        lefts = sorted(opened | {(j+1) % len(self.rows) for j in opened})
        return tau, raw, opened, groups, lefts

    def admissible(self, support):
        return not self.disabled.intersection(support) and 2*sum(v < self.ring.n for v in support) <= self.ring.n

    def ratio(self, tau, raw, groups, colors, opened):
        return prod(F(sum(self.stage.word_table(g, self.group_at(g, raw), tau, colors, opened)),
                      self.reference_groups[g]) for g in groups)

    def activity(self, support):
        if not self.admissible(support):
            return F(0)
        tau, raw, opened, groups, lefts = self.local(support)
        return self.stage.theta**len(opened)*sum(
            self.ratio(tau, raw, groups, dict(zip(lefts, cs)), opened)
            for cs in product(COLORS, repeat=len(lefts)))

    def work_trial(self, tau, raw, opened, groups, lefts, rng):
        choices, controls, colors = {}, {}, {}
        needed = set(lefts)
        for g in groups:
            group = self.group_at(g, raw)
            k = weighted_index(self.stage.word_table(g, group, tau, {}, ()), rng)
            choices[g] = group.words[k]
            values = group.controls(tau, group.words[k])
            for j, slot in self.ring.positions[g]:
                if j in needed:
                    c = values[slot]
                    controls[j] = c
                    colors[j] = weighted_index([endpoint_sum(c, group.kind == "probe", u, None) for u in COLORS], rng)
        for j in opened:
            test = open_factor(controls[j], colors[j], colors[(j+1) % len(self.rows)], int(j == self.ring.demand_after))
            if not coin(test, rng):
                return None
        return choices

    def thin(self, c, rng):
        if not self.admissible(c):
            return False
        tau, raw, opened, groups, lefts = self.local(c)
        envelope = self.ring.penalty**sum(tau)*self.raw_rate**sum(v >= self.raw_start for v in c)
        if not coin(self.ratio(tau, raw, groups, {}, ())/envelope, rng):
            return False
        return self.work_trial(tau, raw, opened, groups, lefts, rng) is not None

    def gas(self):
        return WeightedGas(self.ports, self.rates, self.activity, self.thin)

    def is_active(self, ones):
        return 2*ones > self.ring.n or (2*ones == self.ring.n and self.active_ties)

    def controls(self, bits):
        return tuple(int(any(bits[abs(v)] == (v > 0) for v in row)) for row in self.rows)

    def color_draw(self, bits, rng):
        ring = self.ring
        steps = [bridge(1, d) for d in BITS]
        matrices = []
        for j, c in enumerate(self.controls(bits)):
            matrices.append(private(c, len(self.rows[j]) == 1))
            for step in range(ring.spacer):
                matrices.append(steps[int(j == ring.demand_after and step == ring.demand_step)])
        after = suffixes(matrices)
        root = weighted_index([after[0][v][v] for v in COLORS], rng)
        current, spins = root, []
        for j, matrix in enumerate(matrices):
            spins.append(current)
            current = weighted_index([matrix[current][v]*after[j+1][v][root] for v in COLORS], rng)
        return bits, tuple(spins)

    def decorate(self, components, rng):
        support = frozenset().union(*components)
        tau, raw, _, _, _ = self.local(support)
        work = {}
        for c in components:
            _, _, opened, groups, lefts = self.local(c)
            words = None
            while words is None:
                words = self.work_trial(tau, raw, opened, groups, lefts, rng)
            work.update(words)
        untouched = [g for g in range(len(self.ring.groups)) if g not in work]
        work.update(self.work_trial(tau, raw, (), untouched, (), rng))
        ordered = tuple(work[g] for g in range(len(self.ring.groups)))
        bits, _ = self.body.named_draw(raw, (tau, ordered, ()))
        return self.color_draw(bits, rng)

    def enumerate_sectors(self, chosen_phase=None, rng=None):
        """Integer masses and an optional weighted reservoir over the named Booleans."""
        @cache
        def native(c, probe, shift):
            connector = [[v//3 for v in row] for row in bridge(self.ring.spacer, shift)]
            return mul(private(c, probe), connector)

        total, chosen = [0, 0], None
        for word in product(BITS, repeat=len(self.free_names)):
            bits = self.pins | dict(zip(self.free_names, word))
            phase = int(self.is_active(sum(bits[v] for v in self.body.selector_ids)))
            weight = trace_chain([native(c, len(self.rows[j]) == 1, j == self.ring.demand_after)
                                  for j, c in enumerate(self.controls(bits))])
            total[phase] += weight
            if phase == chosen_phase and rng.randrange(total[phase]) < weight:
                chosen = bits
        return total, chosen

    def sample_passive(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        if len(self.free_names) <= 16:
            _, bits = self.enumerate_sectors(0, rng)
            return self.color_draw(bits, rng)
        gas = self.gas()
        while True:
            components = gas.sample(gas.host, rng)
            if not self.is_active(sum(v < self.ring.n for c in components for v in c)):
                return self.decorate(components, rng)

    def sample_full_on_no(self, rng=None):
        """All-input expected polynomial time, with exact full law on unpinned gap-NO."""
        if self.pins:
            raise ValueError("the full gap-NO phase bound uses the unpinned input")
        return self.sample_clipped(rng)

    def sample_clipped(self, rng=None):
        """Keep both pinned phase laws and give active probability min(w, 2^-H_free)."""
        rng = SystemRandom() if rng is None else rng
        trials = 1 << len(self.free_names)
        if rng.randrange(trials) == 0:
            total, candidate = self.enumerate_sectors(1, rng)
            if coin(min(F(1), F(trials*total[1], sum(total))), rng):
                return self.color_draw(candidate, rng)
        return self.sample_passive(rng)

    def certifies_active_cap(self, violation_lower_bound=None):
        """At original compiler strengths, certify w <= 2^-H_free from a raw loss bound.

        A supplied integer must lower-bound the number of violated source clauses
        for every completion of the pins. By default count just clauses whose
        every literal is fixed false.
        """
        clauses = [literals for literals in self.literals if literals]
        if violation_lower_bound is None:
            raw_pins = [self.pins.get(v) for v in self.body.parent_ids]
            violation_lower_bound = sum(all(raw_pins[i] == 1-value for i, value in clause)
                                        for clause in clauses)
        elif not isinstance(violation_lower_bound, int) or not 0 <= violation_lower_bound <= len(clauses):
            raise ValueError("the certified loss must be an integer between zero and the source clause count")
        net_loss = violation_lower_bound - sum(self.pins.values())
        if net_loss <= 0:
            return False
        n = self.ring.n
        free_work = len(self.body.parent_ids) + len(clauses) - len(self.pins)
        return F(51, 50)**n * (1 << (2*free_work+3*n)) * self.ring.penalty**net_loss <= 1

    def weight_bounds(self, epsilon, *, full_on_no=False):
        if full_on_no and self.pins:
            raise ValueError("use relative accuracy in (0,1] and an unpinned source for the full NO count")
        return self._weight_bounds(epsilon, include_active=full_on_no)

    def full_weight_bounds_under_cap(self, epsilon):
        """Bound the full pinned mass assuming the true active probability is at most 2^-H_free."""
        return self._weight_bounds(epsilon, include_active=True)

    def _weight_bounds(self, epsilon, *, include_active):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must be in (0,1]")
        tail = F(1, 1 << self.ring.n)
        cap = F(1, 1 << len(self.free_names)) if include_active else F(0)
        if epsilon < 8*max(tail, cap) or len(self.free_names) <= 16:
            totals, _ = self.enumerate_sectors()
            exact = sum(totals) if include_active else totals[0]
            return exact, exact
        gas = self.gas()
        lo = hi = self.stage.scale*self.reference
        for _, _, a, b in chart_factors(gas, epsilon/(8*len(gas.host))):
            lo *= a
            hi *= b
        hi /= 1-cap
        return lo*(1-tail), hi
