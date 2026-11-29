"""Exact full draws and deterministic pinned partition intervals on decoded vote layers."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache, lru_cache
from itertools import product
from math import prod
from random import SystemRandom

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from conditional_vote_chart_counts import covered_baseline, raw_interval
from passive_packet_perfect_sample import coin, weighted_index
from sampling_decoded_balanced_vote_layers import DecodedVoteLaw
from winding_at_signed_five_row_junctions import BITS, COLD, complete_source_word


@cache
def row_losses(decorated, truth, anchor):
    """Loss for each private word with pad zero, at the given three literal values."""
    root, last, blocks = print_native([(1,2,3)], decorated)
    masks = literal_masks(blocks[0])
    prefix = sum(bit << i for i,bit in enumerate(truth)) | (anchor << (root-1))
    losses = tuple(loss(masks, prefix | (word << root)) for word in range(1 << (last-root-1)))
    normalizer = sum(count * COLD**score for score,count in Counter(losses).items())
    return losses, normalizer


@lru_cache(maxsize=256)
def row_fiber(decorated, truth, anchor, fixed_mask, fixed_value):
    """Probability and exact conditional energy classes of a named private observation."""
    losses, total = row_losses(decorated, truth, anchor)
    classes = defaultdict(list)
    for word, score in enumerate(losses):
        if word & fixed_mask == fixed_value:
            classes[score].append(word)
    groups = tuple(classes.values())
    weights = tuple(len(group)*COLD**score for score,group in classes.items())
    return sum(weights)/total, groups, weights


def assignments(names):
    for bits in product(BITS, repeat=len(names)):
        yield dict(zip(names,bits))


class NativeEvidence:
    """Separate the fair pads, global anchor, raw pins, and pinned local paths."""

    def __init__(self, law, pins):
        self.law = law
        self.root = max(law.names)+1
        self.stride = 10+3*int(law.decorated)
        self.raw = {}
        self.pads = {}
        self.rows = {}
        self.anchors = BITS
        if any(not isinstance(v, int) or v <= 0 or bit not in BITS for v,bit in pins.items()):
            raise ValueError("expected Boolean pins on positive native names")
        if law.coordinates is not None:
            inverse = {abs(v):(i,v<0) for i,v in law.coordinates.items()}
            if not pins.keys() <= inverse.keys():
                raise ValueError("unknown printed variable in evidence")
            pins = {inverse[v][0]: bit ^ inverse[v][1] for v,bit in pins.items()}
        source_names = set(law.names)
        touched = set()
        for v,bit in pins.items():
            if v in source_names:
                self.raw[v] = bit
            elif v == self.root:
                self.anchors = (bit,)
            elif self.root < v <= self.root+self.stride*len(law.clauses):
                row, pos = divmod(v-self.root-1, self.stride)
                if pos == self.stride-1:
                    self.pads[v] = bit
                else:
                    mask, value = self.rows.get(row,(0,0))
                    self.rows[row] = (mask | (1 << pos), value | (bit << pos))
                    touched.update(map(abs,law.clauses[row]))
            else:
                raise ValueError("unknown native variable in evidence")
        self.free_touched = tuple(sorted(touched - self.raw.keys()))

    def fiber(self, row, raw, anchor):
        truth = tuple(raw[abs(v)] ^ (v<0) for v in self.law.clauses[row])
        return row_fiber(self.law.decorated, truth, anchor, *self.rows[row])

    def anchor_weights(self, raw):
        return tuple(prod((self.fiber(row,raw,a)[0] for row in self.rows), start=F(1))
                     for a in self.anchors)

    def likelihood(self, raw):
        # One common factor for the fair anchor and one for each pinned pad go outside.
        return sum(self.anchor_weights(raw))

    def complete(self, raw, rng, anchor=None):
        a = self.anchors[weighted_index(self.anchor_weights(raw),rng)] if anchor is None else anchor
        law = self.law
        word = complete_source_word(law.clauses,law.decorated,COLD,raw,rng,anchor=a)
        for row in self.rows:
            _, groups, weights = self.fiber(row,raw,a)
            group = groups[weighted_index(weights,rng)]
            local = group[rng.randrange(len(group))]
            first = self.root+1+self.stride*row
            for pos in range(self.stride-1):
                word[first+pos] = (local >> pos) & 1
        word.update(self.pads)
        if law.coordinates is None:
            return word
        return {abs(v):word[i] ^ (v<0) for i,v in law.coordinates.items()}


def free_components(law, raw):
    unseen = {i for i,v in enumerate(law.names) if v not in raw}
    components = []
    while unseen:
        first = unseen.pop()
        sites = [first]
        for i in sites:
            adjacent = unseen & law.gases[0].ports[i]
            sites.extend(adjacent)
            unseen.difference_update(adjacent)
        components.append(tuple(law.names[i] for i in sorted(sites)))
    return components


class ComponentEvidence:
    """Separate the exact source factors into connected free parts at each fixed anchor."""

    def __init__(self, evidence, components):
        self.evidence = evidence
        self.components = components
        law = evidence.law
        owner = {v:i for i,part in enumerate(components) for v in part}
        factors = [Counter() for _ in range(len(components)+1)]
        for i,row in enumerate(law.clauses):
            part = next((owner[abs(v)] for v in row if abs(v) in owner), len(components))
            factors[part][row, evidence.rows.get(i)] += 1

        def mass(raw, anchor, rows):
            result = F(1)
            for (row, observed), copies in rows.items():
                truth = tuple(raw[abs(v)] ^ (v<0) for v in row)
                value = law.weights[sum(truth)]
                if observed is not None:
                    value *= row_fiber(law.decorated,truth,anchor,*observed)[0]
                result *= value**copies
            return result

        self.masses = []
        self.choices = []
        for anchor in evidence.anchors:
            total = mass(evidence.raw,anchor,factors[-1])
            tables = []
            for i,part in enumerate(components):
                table = [mass(evidence.raw | bits,anchor,factors[i]) for bits in assignments(part)]
                total *= sum(table)
                tables.append(table)
            self.masses.append(total)
            self.choices.append(tables)

    def partition(self):
        law = self.evidence.law
        return sum(self.masses)*law.unit**len(law.clauses)/(1 << len(self.evidence.pads))

    def sample(self, rng):
        index = weighted_index(self.masses,rng)
        raw = dict(self.evidence.raw)
        for part, weights in zip(self.components,self.choices[index]):
            label = weighted_index(weights,rng)
            for j,v in enumerate(reversed(part)):
                raw[v] = (label >> j) & 1
        return self.evidence.complete(raw,rng,self.evidence.anchors[index])


class ConditionalVoteLaw(DecodedVoteLaw):
    """Pins use names in the supplied printing, or canonical native names for a source input."""

    def _method(self, evidence):
        baseline = covered_baseline(self,evidence.raw)
        covered = 0 if baseline is None else len(baseline[2])
        extra = len(evidence.raw)-covered+len(evidence.free_touched)
        components = free_components(self,evidence.raw)
        width = max(map(len,components),default=0)
        if width <= max(12,extra):
            return baseline, ComponentEvidence(evidence,components)
        return baseline, None

    def partition_interval(self, epsilon, *, pins=None):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("expected relative width in (0,1]")
        if not pins:
            return super().partition_interval(epsilon)
        evidence = NativeEvidence(self,pins)
        if not evidence.raw and not evidence.rows:
            low,high = super().partition_interval(epsilon)
            factor = F(len(evidence.anchors), 1 << (1+len(evidence.pads)))
            return factor*low,factor*high
        _, components = self._method(evidence)
        if components is not None:
            z = components.partition()
            return z,z
        low = high = F(0)
        for bits in assignments(evidence.free_touched):
            raw = evidence.raw | bits
            weight = evidence.likelihood(raw)
            lo,hi = raw_interval(self,raw,epsilon)
            low += weight*lo
            high += weight*hi
        scale = 1 << (1+len(evidence.pads))
        return low/scale,high/scale

    def sample_exact(self, rng=None, *, pins=None):
        if not pins:
            return super().sample_exact(rng)
        rng = SystemRandom() if rng is None else rng
        evidence = NativeEvidence(self,pins)
        if not evidence.raw and not evidence.rows:
            return evidence.complete(self.draw_sources(rng),rng)
        baseline, components = self._method(evidence)
        if components is not None:
            return components.sample(rng)
        fixed = {} if baseline is None else baseline[2]
        extra = {v:b for v,b in evidence.raw.items() if v not in fixed}
        ceiling = max(evidence.likelihood(evidence.raw | bits) for bits in assignments(evidence.free_touched))
        while True:
            if baseline is None:
                raw = self.draw_sources(rng)
            else:
                index,host,_ = baseline
                groups = self.gases[index].sample(host,rng)
                mask = self.centers[index] ^ sum(1 << v for group in groups for v in group)
                raw = {v:(mask >> i)&1 for i,v in enumerate(self.names)}
            if all(raw[v] == bit for v,bit in extra.items()) and coin(evidence.likelihood(raw)/ceiling,rng):
                return evidence.complete(raw,rng)
