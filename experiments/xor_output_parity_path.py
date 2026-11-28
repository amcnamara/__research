"""Sample the physical XOR path conditional on one aggregate output parity per edge."""

from collections import defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction as F
from functools import cache, lru_cache
from itertools import product
from math import prod
from random import SystemRandom

from interior_selector_marginal import bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, COLORS, DispersedRing, chart_selector, endpoint_sum
from passive_packet_perfect_sample import coin, weighted_index
from physical_xor_parent_law import DecodedGateBody, ParentStage, decode_gate_body, open_factor
from xor_output_pin_resets import ordered_path


def parity_suffix(pairs):
    tails = [(1, 0)]*(len(pairs)+1)
    for j in reversed(range(len(pairs))):
        a, b = pairs[j]
        even, odd = tails[j+1]
        tails[j] = (a*even+b*odd, a*odd+b*even)
    return tails


def output_pairs(groups, tables):
    return [tuple(sum(weight for weight, word in zip(t, group.words) if word[0] == y) for y in BITS)
            for group, t in zip(groups, tables)]


def sample_work_words(groups, tables, remaining, rng):
    if remaining is None:
        return [group.words[weighted_index(t, rng)] for group, t in zip(groups, tables)]
    pairs = output_pairs(groups, tables)
    tails = parity_suffix(pairs)
    words = []
    for j, (group, t) in enumerate(zip(groups, tables)):
        y = weighted_index([pairs[j][x]*tails[j+1][remaining ^ x] for x in BITS], rng)
        index = weighted_index([w if bits[0] == y else 0 for w, bits in zip(t, group.words)], rng)
        words.append(group.words[index])
        remaining ^= y
    return words


class ParityStage(ParentStage):
    def __init__(self, source, syndromes, copies=24):
        super().__init__(source.base, source.reads, source.count, source.pins)
        self.source = source
        self.syndromes = dict(syndromes)
        if copies < 2 or copies % 2:
            raise ValueError("each edge needs an even number of output copies")
        by_edge = defaultdict(list)
        for g, group in enumerate(self.base.groups):
            if group.kind == "copy":
                if group.table not in ((0, 1, 1, 0), (1, 0, 0, 1)):
                    raise ValueError("every output must be an XOR or its complement")
                by_edge[tuple(sorted(self.reads[g]))].append(g)
        ordered_path(self.count, by_edge)
        if any(len(gs) != copies for gs in by_edge.values()):
            raise ValueError("inconsistent path output multiplicities")
        if not self.syndromes.keys() <= by_edge.keys() or any(z not in BITS for z in self.syndromes.values()):
            raise ValueError("a syndrome must name a path edge and a Boolean parity")
        self._set_output_blocks(tuple(tuple(gs) for _, gs in sorted(by_edge.items())))
        self.targets = tuple(self.syndromes.get(e) for e in sorted(by_edge))+(None,)*(len(self.members)-len(by_edge))

    def _set_output_blocks(self, blocks):
        self.edge_groups = tuple(blocks)
        ordinary = [(g,) for g, group in enumerate(self.base.groups) if group.kind != "copy"]
        self.members = self.edge_groups+tuple(ordinary)
        self.scopes = [tuple(sorted(set().union(*(self.reads[g] for g in gs)))) for gs in self.members]
        self.zones = [frozenset().union(*(self.base.zones[g] for g in gs)) for gs in self.members]
        self.at = [[] for _ in self.base.ports]
        parent_zones = [set() for _ in range(self.count)]
        by_vertex = [set() for _ in self.base.ports]
        for i, zone in enumerate(self.zones):
            parents = self.free.intersection(self.scopes[i])
            for p in parents:
                parent_zones[p].update(zone)
            for v in zone:
                self.at[v].append(i)
                by_vertex[v].update(parents)
        self.parent_zones = tuple(map(frozenset, parent_zones))
        self.by_vertex = tuple(map(frozenset, by_vertex))
        self._block_ref = lru_cache(maxsize=10*len(self.members))(self.block_reference)

    def port(self, v):
        enlarged = frozenset().union(*(self.zones[i] for i in self.at[v]))
        return (enlarged.union(*(self.parent_zones[j] for j in self.by_vertex[v])))-{v}

    def tables(self, i, tau, h, colors, opened):
        return [self.word_table(g, self.parent_group(g, h), tau, colors, opened) for g in self.members[i]]

    def pairs(self, i, tables):
        return output_pairs([self.base.groups[g] for g in self.members[i]], tables)

    def block_mass(self, i, tables):
        target = self.targets[i]
        if target is None:
            return prod(sum(row) for row in tables)
        return parity_suffix(self.pairs(i, tables))[0][target]

    def block_words(self, i, tables, rng):
        groups = self.members[i]
        words = sample_work_words([self.base.groups[g] for g in groups], tables, self.targets[i], rng)
        return dict(zip(groups, words))

    def block_reference(self, i, b, inputs):
        h = dict(zip(self.scopes[i], inputs))
        return self.block_mass(i, self.tables(i, (b,)*self.base.n, h, {}, ()))

    def reference(self, b):
        lam = self.base.penalty
        p = 2*lam/(1+lam)**2 if b else lam/(1+lam)
        value = self.source.reference(b)
        for i, gs in enumerate(self.edge_groups):
            target = self.targets[i]
            if target is not None:
                offset = sum(self.base.groups[g].table[0] for g in gs) % 2 if b else 0
                value *= (1+(-1)**(target ^ offset)*(1-2*p)**len(gs))/2
        return value

    def local(self, b, component):
        tau, opened = self.base.objects(b, component)
        blocks = sorted({i for v in component for i in self.at[v]})
        parents = sorted(set().union(*(self.by_vertex[v] for v in component)))
        lefts = sorted(set(opened) | {(j+1) % len(self.base.letters) for j in opened})
        return tau, frozenset(opened), blocks, parents, lefts

    def local_ratio(self, b, tau, blocks, h, colors, opened):
        return prod(F(self.block_mass(i, self.tables(i, tau, h, colors, opened)),
                      self._block_ref(i, b, tuple(h[j] for j in self.scopes[i]))) for i in blocks)

    def trial(self, b, component, rng, *, selector_rate=None):
        s = sum(v < self.base.n for v in component)
        if 2*s > self.base.n:
            return None
        tau, opened, blocks, parents, lefts = self.local(b, component)
        chosen = self.draw_reference(b, parents, rng)
        h = self.pins | chosen
        envelope = self.base.penalty if selector_rate is None else selector_rate
        if not coin(self.local_ratio(b, tau, blocks, h, {}, ())/envelope**s, rng):
            return None
        needed = set(lefts)
        colors, controls, outputs = {}, {}, {}
        for i in blocks:
            words = self.block_words(i, self.tables(i, tau, h, {}, ()), rng)
            for g, word in words.items():
                group = self.parent_group(g, h)
                if group.kind == "copy":
                    outputs[g] = word[0]
                bits = group.controls(tau, word)
                for j, slot in self.base.positions[g]:
                    if j in needed:
                        controls[j] = c = bits[slot]
                        colors[j] = weighted_index([endpoint_sum(c, group.kind == "probe", x, None) for x in COLORS], rng)
        for j in opened:
            f = open_factor(controls[j], colors[j], colors[(j+1) % len(self.base.letters)], int(j == self.base.demand_after))
            if not coin(f, rng):
                return None
        return chosen, outputs

    def prepare_joint_sampler(self):
        gases = tuple(self.gas(b) for b in BITS)
        choose = chart_selector(gases, tuple(self.reference(b) for b in BITS))

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                b = choose(rng)
                parts = gases[b].sample(gases[b].host, rng)
                tau, _ = self.base.objects(b, frozenset().union(*parts))
                if b == int(2*sum(tau) > self.base.n):
                    break
            h, outputs = dict(self.pins), {}
            for c in parts:
                keep = self.trial(b, c, rng)
                while keep is None:
                    keep = self.trial(b, c, rng)
                new_parents, new_outputs = keep
                h.update(new_parents)
                outputs.update(new_outputs)
            h.update(self.draw_reference(b, self.free-h.keys(), rng))
            for i, gs in enumerate(self.edge_groups):
                if gs[0] not in outputs:
                    words = self.block_words(i, self.tables(i, tau, h, {}, ()), rng)
                    outputs.update({g: w[0] for g, w in words.items()})
            return tuple(h[i] for i in range(self.count)), outputs
        return draw

    def prepare_sampler(self):
        joint = self.prepare_joint_sampler()
        return lambda rng=None: joint(rng)[0]

    def prepare_full_sampler(self, *, ring_type=DispersedRing):
        joint = self.prepare_joint_sampler()

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            parents, outputs = joint(rng)
            # Return each now-fixed output to its original five-selector work group.
            groups = [self.parent_group(g, parents) for g in range(len(self.reads))]
            for g, y in outputs.items():
                group = groups[g]
                groups[g] = replace(group, words=tuple(w for w in group.words if w[0] == y))
            ring = ring_type(self.base.n, groups, self.base.letters, self.base.demand_after,
                             self.base.spacer, self.base.penalty, self.base.demand_step)
            return parents, ring.prepare_sampler()(rng)
        return draw

    def allowed(self, words):
        return all(self.targets[i] is None or sum(words[g][0] for g in gs) % 2 == self.targets[i]
                   for i, gs in enumerate(self.edge_groups))

    def observation_factor(self, words):
        return int(self.allowed(words))

    def atom_weight(self, parents, completion):
        weight = super().atom_weight(parents, completion)
        return weight*self.observation_factor(completion[1]) if weight else 0

    def exact_count(self):
        ring = self.base

        @cache
        def native(c, probe, shift):
            return mul(private(c, probe), [[z//3 for z in row] for row in bridge(ring.spacer, shift)])

        total = 0
        free = sorted(self.free)
        for values in product(BITS, repeat=len(free)):
            h = self.pins | dict(zip(free, values))
            groups = [self.parent_group(g, h) for g in range(len(self.reads))]
            for words in product(*(group.words for group in groups)):
                factor = self.observation_factor(words)
                if factor:
                    for tau in product(BITS, repeat=ring.n):
                        controls = [group.controls(tau, w) for group, w in zip(groups, words)]
                        total += factor*trace_chain([native(controls[g][s], groups[g].kind == "probe", j == ring.demand_after)
                                                    for j, (g, s) in enumerate(ring.letters)])
        return total

    def observation_probability(self, epsilon):
        accuracy = F(epsilon)/4
        lo, hi = self.count_interval(accuracy)
        base_lo, base_hi = self.source.count_interval(accuracy)
        return F(lo, base_hi), min(F(1), F(hi, base_lo))


@dataclass
class ParityPath:
    body: DecodedGateBody
    stage: ParityStage

    def prepare_sampler(self):
        full_draw = self.stage.prepare_full_sampler()
        return lambda rng=None: self.body.named_draw(*full_draw(rng))


def from_parity_clauses(clauses, spacer, demand_after, syndromes, parent_pins=None, demand_step=None):
    """Syndromes name unordered pairs of printed parent IDs. Omitted edges are unobserved."""
    body = decode_gate_body(clauses, spacer, demand_after, parent_pins, demand_step)
    index = {v: j for j, v in enumerate(body.parent_ids)}
    observed = {}
    for (u, v), z in syndromes.items():
        edge = tuple(sorted((index[u], index[v])))
        if edge in observed:
            raise ValueError("a path edge has two reported syndromes")
        observed[edge] = z
    return ParityPath(body, ParityStage(body.stage, observed))
