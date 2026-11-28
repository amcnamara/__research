"""Physical XOR path with unknown parents and observed outputs between homogeneous resets."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from functools import lru_cache
from itertools import groupby, product
from math import prod
from random import SystemRandom

from interior_selector_marginal import A, IDENTITY, bridge, mul, private
from known_parent_xor_gas import BITS, DispersedRing, chart_factors, scaled_coin
from passive_packet_perfect_sample import coin
from physical_xor_parent_law import ParentStage, decode_gate_body


class PathReference:
    """Exact two-state reference for both selector phases, including arbitrary parent pins."""

    def __init__(self, order, imbalances, penalty, pins):
        self.order = tuple(order)
        self.imbalances = tuple(imbalances)
        self.penalty = F(penalty)
        self.pins = dict(pins)
        error_odds = 2*self.penalty / (1+self.penalty**2)
        self.active_odds = tuple(error_odds**d for d in self.imbalances)
        if len(self.active_odds)+1 != len(self.order) or len(set(self.order)) != len(self.order):
            raise ValueError("the parent order must be a simple path")
        self.partition = lru_cache(maxsize=2)(lambda b: sum(self.forward(b)[-1]))

    def forward(self, b, extra=None):
        fixed = self.pins | (extra or {})
        previous = None
        rows = []
        for i, v in enumerate(self.order):
            unary = [int(v not in fixed or x == fixed[v]) * (1 if b or not x else self.penalty) for x in BITS]
            if previous is None:
                row = unary
            else:
                r = self.active_odds[i-1] if b else 1
                row = [unary[0]*(previous[0]+r*previous[1]), unary[1]*(r*previous[0]+previous[1])]
            rows.append(row)
            previous = row
        return rows

    def probability(self, b, parents, word):
        fixed = dict(zip(parents, word))
        if any(v in self.pins and self.pins[v] != x for v, x in fixed.items()):
            return F(0)
        return F(sum(self.forward(b, fixed)[-1]), self.partition(b))

    def draw(self, b, rng):
        rows = self.forward(b)
        word = {}
        for i in reversed(range(len(self.order))):
            weights = rows[i].copy()
            if i+1 < len(self.order) and b:
                weights[1-word[self.order[i+1]]] *= self.active_odds[i]
            word[self.order[i]] = int(coin(F(weights[1], sum(weights)), rng))
        return word

    def blocks(self):
        blocks = []
        for i, v in enumerate(self.order):
            if v in self.pins:
                continue
            if i and self.order[i-1] not in self.pins and self.imbalances[i-1]:
                blocks[-1].append(v)
            else:
                blocks.append([v])
        return tuple(tuple(block) for block in blocks)


def ordered_path(count, multiplicities):
    neighbors = {v: [] for v in range(count)}
    for u, v in multiplicities:
        if u == v:
            raise ValueError("a parent edge must have distinct endpoints")
        neighbors[u].append(v)
        neighbors[v].append(u)
    ends = sorted(v for v, ns in neighbors.items() if len(ns) == 1)
    if len(ends) != 2 or any(len(ns) not in (1, 2) for ns in neighbors.values()):
        raise ValueError("expected a path of parent pairs")
    order = [ends[0]]
    while True:
        previous = order[-2] if len(order) > 1 else None
        following = [v for v in neighbors[order[-1]] if v != previous]
        if not following:
            break
        order.append(following[0])
    if len(order) != count:
        raise ValueError("the parent path must be connected")
    return order


class PinnedOutputStage(ParentStage):
    """Use correlations inside each reference block and keep both endpoints of a reset edge."""

    def __init__(self, source, observations):
        super().__init__(source.base, source.reads, source.count, source.pins)
        self.source = source
        self.observations = dict(observations)
        copies = {g for g, group in enumerate(source.base.groups) if group.kind == "copy"}
        if not self.observations.keys() <= copies or any(x not in BITS for x in self.observations.values()):
            raise ValueError("an observation must pin the output of a copy group to a bit")
        groups = list(source.base.groups)
        self.multiplicities = Counter()
        imbalances = Counter()
        for g in sorted(copies):
            group = groups[g]
            if group.table != (0, 1, 1, 0):
                raise ValueError("the reset stage requires XOR outputs")
            edge = tuple(sorted(self.reads[g]))
            self.multiplicities[edge] += 1
            if g in self.observations:
                bit = self.observations[g]
                imbalances[edge] += 1-2*bit
                groups[g] = replace(group, words=tuple(w for w in group.words if w[0] == bit))
        order = ordered_path(self.count, self.multiplicities)
        imbalance = [imbalances[tuple(sorted(edge))] for edge in zip(order, order[1:])]
        self.path = PathReference(order, imbalance, source.base.penalty, self.pins)
        self.base = DispersedRing(source.base.n, groups, source.base.letters, source.base.demand_after,
                                  source.base.spacer, source.base.penalty, source.base.demand_step)
        self.blocks = self.path.blocks()
        self.block_of = {v: block for block in self.blocks for v in block}
        zones = list(self.parent_zones)
        for block in self.blocks:
            joint = frozenset().union(*(self.parent_zones[v] for v in block))
            for v in block:
                zones[v] = joint
        self.parent_zones = tuple(zones)
        self._empty = lru_cache(maxsize=2)(self.empty_reference)

    def empty_reference(self, b):
        baseline = prod(self._denominator(g, b, (0,)*len(scope)) for g, scope in enumerate(self.reads))
        return baseline * self.path.partition(b)

    def reference(self, b):
        return self._empty(b)

    def reference_probability(self, b, parents, word):
        return self.path.probability(b, parents, word)

    def draw_reference(self, b, parents, rng):
        if not parents:
            return {}
        touched = {self.block_of[v] for v in parents}
        sample = self.path.draw(b, rng)
        return {v: sample[v] for block in touched for v in block}

    def with_parent_pins(self, extra):
        if any(v in self.pins and x != self.pins[v] for v, x in extra.items()):
            raise ValueError("new and existing parent pins conflict")
        start = ParentStage(self.source.base, self.reads, self.count, self.pins | extra)
        return PinnedOutputStage(start, self.observations)

    def parent_probability(self, extra, epsilon):
        if any(v in self.pins and x != self.pins[v] for v, x in extra.items()):
            return F(0), F(0)
        precision = F(epsilon, 4)
        lower, upper = self.count_interval(precision)
        lo, hi = self.with_parent_pins(extra).count_interval(precision)
        return F(lo, upper), min(F(1), F(hi, lower))

    def exact_count(self):
        # The tiny-precision fallback can sum a contiguous group's private words before advancing.
        ring = self.base
        runs = [(g, list(items)) for g, items in groupby(enumerate(ring.letters), key=lambda item: item[1][0])]
        if len(runs) != len(ring.groups):
            return super().exact_count()
        order = [(g, tuple((slot, j == ring.demand_after) for j, (_, slot) in items)) for g, items in runs]
        steps = {(c, probe, demand): mul(private(c, probe), [[z//3 for z in row] for row in bridge(ring.spacer,demand)])
                 for c, probe, demand in product(BITS, repeat=3)}

        @lru_cache(maxsize=None)
        def group_matrix(kind, control_rows, positions):
            result = [[0]*3 for _ in range(3)]
            for row in control_rows:
                value = IDENTITY
                for slot, demand in positions:
                    value = mul(value, steps[row[slot], kind == "probe", demand])
                for i, j in product(range(3), repeat=2):
                    result[i][j] += value[i][j]
            return result

        total = 0
        free = sorted(self.free)
        for bits in product(BITS, repeat=len(free)):
            h = self.pins | dict(zip(free, bits))
            for tau in product(BITS, repeat=ring.n):
                value = IDENTITY
                for g, positions in order:
                    group = self.parent_group(g, h)
                    rows = tuple(tuple(group.controls(tau, w)) for w in group.words)
                    value = mul(value, group_matrix(group.kind, rows, positions))
                total += sum(value[i][i] for i in range(3))
        return total

    def atom_weight(self, parents, completion):
        """Original integer mass of a fully specified parent, work, selector and color word."""
        ring = self.base
        tau, work, colors = completion
        if (len(parents) != self.count or any(x not in BITS for x in parents)
                or any(parents[v] != x for v, x in self.pins.items())
                or len(tau) != ring.n or any(x not in BITS for x in tau)
                or len(work) != len(ring.groups) or len(colors) != (ring.spacer+1)*len(ring.letters)
                or any(x not in range(3) for x in colors)):
            return 0
        controls = []
        for g, w in enumerate(work):
            group = self.parent_group(g, parents)
            if tuple(w) not in group.words:
                return 0
            controls.append(group.controls(tau, w))
        weight = 1
        for j, (g, slot) in enumerate(ring.letters):
            start = j*(ring.spacer+1)
            left, right = colors[start:start+2]
            weight *= private(controls[g][slot], ring.groups[g].kind == "probe")[left][right]
            for step in range(ring.spacer):
                following = colors[(start+step+2) % len(colors)]
                demand = int(j == ring.demand_after and step == ring.demand_step)
                weight *= A + int((right-following-demand) % 3 == 0)
                right = following
        return weight

    def atom_probability(self, parents, completion, epsilon):
        weight = self.atom_weight(parents, completion)
        if not weight:
            return F(0), F(0)
        lower, upper = self.count_interval(epsilon)
        return F(weight, upper), min(F(1), F(weight, lower))


def from_observed_private_clauses(clauses, spacer, demand_after, output_pins, parent_pins=None, demand_step=None):
    """Decode a printed 24-copy path. Both pin mappings use printed Boolean identifiers."""
    body = decode_gate_body(clauses, spacer, demand_after, pins=parent_pins, demand_step=demand_step)
    output_groups = {names[0]: g for g, names in enumerate(body.work_ids) if body.stage.base.groups[g].kind == "copy"}
    if not output_pins.keys() <= output_groups.keys():
        raise ValueError("a requested output pin is absent from the printed output groups")
    stage = PinnedOutputStage(body.stage, {output_groups[v]: x for v, x in output_pins.items()})
    if set(stage.multiplicities.values()) != {24}:
        raise ValueError("each printed parent edge must carry 24 output copies")
    return replace(body, stage=stage)


class SeparatorMixture:
    """Condition on the least number of path vertices leaving runs of the requested size."""

    def __init__(self, stage, max_block=21):
        if max_block < 1:
            raise ValueError("the maximum block size must be positive")
        self.separators = tuple(v for block in stage.blocks for v in block[max_block::max_block+1])
        self.stages = [stage.with_parent_pins(dict(zip(self.separators, bits)))
                       for bits in product(BITS, repeat=len(self.separators))]

    def count_interval(self, epsilon):
        bounds = [stage.count_interval(epsilon) for stage in self.stages]
        return sum(lo for lo, _ in bounds), sum(hi for _, hi in bounds)

    def prepare_sampler(self):
        """Exact parents over disjoint assignments, without rejecting their original observations."""
        charts = [(stage, b, stage.gas(b)) for stage in self.stages for b in BITS]
        m = len(charts[0][2].host)
        scale = m*len(charts)
        data, weights = [], []
        for stage, b, gas in charts:
            row = [(graph, v, (1+F(1,8*scale))/lo)
                   for graph, v, lo, _ in chart_factors(gas, F(1,16*scale))]
            data.append(row)
            weights.append(stage.reference(b)/prod(upper for _, _, upper in row))
        total = sum(weights)

        def accepts_other_charts(chosen, rng):
            for i, (_, _, gas) in enumerate(charts):
                if i == chosen:
                    continue
                for graph, v, upper in data[i]:
                    def vacant():
                        return all(v not in component for component in gas.sample(graph, rng))
                    if not scaled_coin(1/upper, vacant, F(1,9*scale), rng):
                        return False
            return True

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                remaining = total
                for i, weight in enumerate(weights):
                    if coin(F(weight, remaining), rng):
                        break
                    remaining -= weight
                if accepts_other_charts(i, rng):
                    stage, b, gas = charts[i]
                    h = stage.draw_chart(b, gas, rng)
                    if h is not None:
                        return h
        return draw
