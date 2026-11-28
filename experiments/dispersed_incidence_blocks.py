"""Exact half-word conditionals on a dispersed physical incidence ring."""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import product
from math import prod
from operator import or_
from random import SystemRandom

from interior_selector_marginal import W
from known_parent_xor_gas import BITS, COLORS, DispersedRing
from padded_xor_physical_completion import decode_clamped_body
from passive_packet_perfect_sample import weighted_index
from physical_xor_parent_law import DecodedGateBody, ParentStage


def subwords(mask):
    """All words supported on a bit mask, including the empty word."""
    value = mask
    while True:
        yield value
        if value == 0:
            return
        value = (value-1) & mask


def bit_union(masks):
    return reduce(or_, masks, 0)


def elimination_order(masks):
    """Eliminate a bit with the smallest remaining joint scope."""
    scopes = set(masks)
    remaining = bit_union(scopes)
    bits = [1 << j for j in range(remaining.bit_length()) if remaining & (1 << j)]
    order = []
    while bits:
        def neighbors(v):
            return bit_union(mask for mask in scopes if mask & v)

        v = min(bits, key=lambda bit: neighbors(bit).bit_count())
        rest = neighbors(v) ^ v
        scopes = {mask for mask in scopes if not mask & v}
        if rest:
            scopes.add(rest)
        bits.remove(v)
        order.append(v)
    return order


class IncidenceBlockStage(ParentStage):
    """Release whole finite-alphabet blocks in the all-spacers-closed reference."""

    def __init__(self, base, group_variants, reads, masks, alphabets):
        self.base = base
        self.reads = tuple(reads)
        self.masks = tuple(masks)
        self.group_variants = group_variants
        self.alphabets = tuple(alphabets)
        self.count = len(alphabets)
        self.free = frozenset(range(self.count))
        self.pins = {}
        self.theta = Fraction(3, W**(base.spacer+1)-1)
        self.scale = Fraction(W**(base.spacer+1)-1, 3*W)**len(base.letters)

        self.reading_groups = [[] for _ in alphabets]
        self.constant_groups = []
        zones = [set() for _ in alphabets]
        by_vertex = [set() for _ in base.ports]
        for g, scope in enumerate(self.reads):
            if scope:
                i, = scope
                self.reading_groups[i].append(g)
                zones[i].update(base.zones[g])
                for v in base.zones[g]:
                    by_vertex[v].add(i)
            else:
                self.constant_groups.append(g)
        self.parent_zones = tuple(map(frozenset, zones))
        self.by_vertex = tuple(map(frozenset, by_vertex))
        self.orders = [elimination_order(masks[g] for g in groups) for groups in self.reading_groups]
        self._group_mass = lru_cache(maxsize=None)(self._isolated_group_mass)
        self._factors = lru_cache(maxsize=None)(self._block_factors)
        self._block_total = lru_cache(maxsize=None)(lambda b, i: self.block_mass(b, i, 0, 0))

    def parent_group(self, g, h):
        scope = self.reads[g]
        key = (h[scope[0]] & self.masks[g]) if scope else 0
        return self.group_variants[g][key]

    def _isolated_group_mass(self, g, b, projection):
        group = self.group_variants[g][projection]
        return sum(self.word_table(g, group, (b,)*self.base.n, {}, ()))

    def _denominator(self, g, b, labels):
        return self._group_mass(g, b, (labels[0] & self.masks[g]) if labels else 0)

    def _block_factors(self, b, i):
        tables = {}
        for g in self.reading_groups[i]:
            mask = self.masks[g]
            if mask not in tables:
                tables[mask] = {value: 1 for value in subwords(mask)}
            for value in tables[mask]:
                tables[mask][value] *= self._group_mass(g, b, value)
        return tuple(tables.items())

    def block_mass(self, b, i, pin_mask, pin_value):
        """Sum the closed reference at the specified partial label by variable elimination."""
        tables = self._factors(b, i)
        for v in self.orders[i]:
            touched = [(mask, table) for mask, table in tables if mask & v]
            keep = [(mask, table) for mask, table in tables if not mask & v]
            next_mask = bit_union(mask for mask, _ in touched) ^ v
            options = (v & pin_value,) if pin_mask & v else (0, v)
            projected = {}
            for key in subwords(next_mask):
                projected[key] = sum(prod(table[(key | setting) & mask] for mask, table in touched)
                                     for setting in options)
            tables = keep + [(next_mask, projected)]
        return prod(table[0] for _, table in tables)

    def reference(self, b):
        constant = prod(self._group_mass(g, b, 0) for g in self.constant_groups)
        return constant * prod(self._block_total(b, i) for i in self.free)

    def reference_probability(self, b, parents, word):
        result = Fraction(1)
        for i, value in zip(parents, word):
            mask = len(self.alphabets[i])-1
            result *= Fraction(self.block_mass(b, i, mask, value), self._block_total(b, i))
        return result

    def draw_reference(self, b, parents, rng):
        drawn = {}
        for i in parents:
            pin_mask = value = 0
            total = self._block_total(b, i)
            for bit in self.orders[i]:
                pin_mask |= bit
                zero = self.block_mass(b, i, pin_mask, value)
                if weighted_index([zero, total-zero], rng):
                    value |= bit
                    total -= zero
                else:
                    total = zero
            drawn[i] = value
        return drawn

    def activity(self, b, component):
        if 2*sum(v < self.base.n for v in component) > self.base.n:
            return Fraction(0)
        tau, opened, groups, touched, lefts = self.local(b, component)
        # The untouched coordinates in a touched block still have their
        # reference conditional law. Sum them by the same pinned elimination.
        masks = {i: 0 for i in touched}
        for g in groups:
            for i in self.reads[g]:
                masks[i] |= self.masks[g]
        marginals = [{v: Fraction(self.block_mass(b, i, masks[i], v), self._block_total(b, i))
                      for v in subwords(masks[i])} for i in touched]
        total = Fraction(0)
        for values in product(*marginals):
            h = dict(zip(touched, values))
            probability = prod(table[v] for table, v in zip(marginals, values))
            expected = sum(self.local_ratio(b, tau, groups, h, dict(zip(lefts, cs)), opened)
                           for cs in product(COLORS, repeat=len(lefts)))
            total += probability * expected
        return self.theta**len(opened) * total

    def fixed_parents(self, labels):
        if len(labels) != self.count or any(v not in a for v, a in zip(labels, self.alphabets)):
            raise ValueError("expected one valid label per free raw block")
        groups = [self.parent_group(g, labels) for g in range(len(self.reads))]
        return DispersedRing(self.base.n, groups, self.base.letters, self.base.demand_after,
                             self.base.spacer, self.base.penalty, self.base.demand_step)

    def exact_count(self):
        return sum(self.fixed_parents(labels).exact_count() for labels in product(*self.alphabets))


@dataclass
class DecodedIncidenceBlocks:
    body: DecodedGateBody
    raw_pins: dict
    blocks: tuple
    stage: IncidenceBlockStage

    def raw_word(self, labels):
        h = dict(self.raw_pins)
        for block, label in zip(self.blocks, labels):
            h.update((v, (label >> j) & 1) for j, v in enumerate(block))
        return h

    def count_interval(self, epsilon):
        return self.stage.count_interval(epsilon)

    def prepare_sampler(self):
        """Return an exact full draw as (Boolean values by printed name, cyclic ternary colors)."""
        sample_blocks = self.stage.prepare_sampler()

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            labels = sample_blocks(rng)
            raw = self.raw_word(labels)
            completion = self.stage.fixed_parents(labels).prepare_sampler()(rng)
            return self.body.named_draw(tuple(raw[v] for v in self.body.parent_ids), completion)
        return draw


def decode_incidence_blocks(clauses, raw_pins, free_blocks, spacer, demand_after, demand_step=None):
    """Read unpadded private letters, with every raw site supplied or in one free block.

    Each gate may read up to three bits in a single block. The incidence
    construction also permits a block consisting of one released center and
    its incident port triples. Additional pins may specify sites within blocks.
    """
    rows = tuple(map(tuple, clauses))
    pins = dict(raw_pins)
    if any(v <= 0 or bit not in BITS for v, bit in pins.items()):
        raise ValueError("expected positive raw identifiers and Boolean pin values")
    blocks = []
    seen = set()
    for group in free_blocks:
        block = tuple(group)
        if len(set(block)) != len(block) or seen.intersection(block) or any(v <= 0 for v in block):
            raise ValueError("raw blocks must contain disjoint positive identifiers")
        seen.update(block)
        remaining = tuple(v for v in block if v not in pins)
        if len(remaining) > 25:
            raise ValueError("a free raw block has more than 25 bits")
        if remaining:
            blocks.append(remaining)
    alphabets = tuple(range(1 << len(block)) for block in blocks)
    owner = {v: (i, 1 << j) for i, block in enumerate(blocks) for j, v in enumerate(block)}

    def clamped_decode(labels):
        word = dict(pins)
        for block, label in zip(blocks, labels):
            word.update((v, (label >> j) & 1) for j, v in enumerate(block))
        body = decode_clamped_body(rows, word, spacer, demand_after, demand_step=demand_step)
        if set(body.parent_ids) != word.keys():
            raise ValueError("expected the unpadded incidence image and every original raw identifier")
        return body, body.stage.fixed_parents(tuple(word[v] for v in body.parent_ids))

    template, base = clamped_decode([0]*len(blocks))
    reads, masks = [], []
    needed = [{0} for _ in blocks]
    for positions in base.positions:
        bits = {owner[abs(v)] for j, _ in positions for v in rows[j] if abs(v) in owner}
        scope = {i for i, _ in bits}
        if len(scope) > 1 or len(bits) > 3:
            raise ValueError("a private group must read at most three sites of a single free block")
        mask = bit_union(bit for _, bit in bits)
        if scope:
            i, = scope
            needed[i].update(subwords(mask))
        reads.append(tuple(scope))
        masks.append(mask)

    # A sparse word realizes each projection on the at-most-three bits a
    # group actually reads. Decode such words across all blocks in parallel.
    # The zeros from the first decoding already supply all constant groups.
    variants = [{0: group} for group in base.groups]
    schedules = list(map(sorted, needed))
    for k in range(1, max(map(len, schedules), default=1)):
        labels = [values[k] if k < len(values) else 0 for values in schedules]
        body, ring = clamped_decode(labels)
        if ring.letters != base.letters or body.work_ids != template.work_ids:
            raise ValueError("clamped words must have the same ordered private groups")
        for g, scope in enumerate(reads):
            if scope:
                projection = labels[scope[0]] & masks[g]
                variants[g].setdefault(projection, ring.groups[g])
    return DecodedIncidenceBlocks(template, pins, tuple(blocks),
                                  IncidenceBlockStage(base, variants, reads, masks, alphabets))
