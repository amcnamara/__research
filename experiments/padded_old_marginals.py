"""Pair the old and XOR-padded physical rings and correct an old-marginal draw."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import isqrt
from random import SystemRandom

from known_parent_xor_gas import BITS, chart_factors
from padded_xor_physical_completion import decode_clamped_body
from sampler_cut_mixtures import mgg_edges


def distances(neighbors, seeds):
    levels = [-1]*len(neighbors)
    queue = deque(seeds)
    for v in queue:
        levels[v] = 0
    while queue:
        u = queue.popleft()
        for v in neighbors[u]:
            if levels[v] < 0:
                levels[v] = levels[u]+1
                queue.append(v)
    return levels


def required_clearance(vertices):
    # Budget l with (7/8)^l <= 1/vertices in the insertion-ratio recursion.
    numerator, denominator, depth = vertices, 1, 0
    while numerator > denominator:
        numerator *= 7
        denominator *= 8
        depth += 1
    return 2*depth+3


@dataclass
class PairedRings:
    old_ids: tuple
    bare_rows: tuple
    padded_rows: tuple
    selector_ids: tuple
    levels: tuple
    row_levels: tuple
    new_sites: frozenset
    old_sites: frozenset
    new_vertices: int
    demand_after: int = 0

    @property
    def clearance(self):
        return min(self.levels[v] for v in self.old_sites)

    def clamped(self, old_word, spacer, padded=True):
        rows = self.padded_rows if padded else self.bare_rows
        return decode_clamped_body(rows, old_word, spacer, self.demand_after)


def make_pair(source, repeat, coupling, *, selector_side=None, padding_side=None):
    """Use one legal selector square and append all new letters at its depth-zero seam.

    Source identifiers must be consecutive from one. padding_side defaults to the
    actual log-squared attachment. A supplied side also permits smaller controls.
    """
    source = tuple(map(tuple, source))
    if not source or any(not 1 <= len(row) <= 3 for row in source):
        raise ValueError("the old source needs nonempty clauses of width at most three")
    original = [row+(row[-1],)*(3-len(row)) for row in source]
    m = len(original)
    variables = {abs(v) for row in original for v in row}
    p = len(variables)
    if variables != set(range(1, p+1)) or repeat < 1 or coupling < 1:
        raise ValueError("expected nonempty signed clauses on the old sites and positive strengths")
    s = (m+1).bit_length() if padding_side is None else padding_side
    if s < 2:
        raise ValueError("the XOR attachment needs at least a side-two square")
    n = s*s
    edges = [(p+1+u, p+1+v) for u, v in mgg_edges(s)]+[(1, p+1)]
    e = len(edges)
    added = []
    for out, (u, v) in enumerate(edges, p+n+1):
        for a, b in product(BITS, repeat=2):
            added.append((out if a ^ b else -out, -u if a else u, -v if b else v))
    live = n+5*e
    q = 3+isqrt(p+m+live-1) if selector_side is None else selector_side
    if q*q < p+m+live or q*q > 16*m:
        raise ValueError("both reductions need room on the same legal selector square")
    selector_edges = mgg_edges(q)
    neighbors = [set() for _ in range(q*q)]
    for u, v in selector_edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    base_level = distances(neighbors, [0])
    reserved = sorted(range(q*q), key=lambda v: (base_level[v], v))[:live]
    levels = distances(neighbors, reserved)
    old_sites = sorted(range(q*q), key=lambda v: (-levels[v], v))[:p+m]
    raw = p+n+e
    selectors = tuple(range(raw+1, raw+1+q*q))
    first_gate = max(selectors)+1
    first_reward = first_gate+m+len(added)
    buckets = [[] for _ in range(max(levels)+1)]
    new_rows = []

    def work(raw_names, clauses, sites, gate_start, new):
        for x, site in zip(raw_names, sites):
            target = new_rows if new else buckets[levels[site]]
            target.extend([(selectors[site], -x)] * repeat)
        for g, (site, (head, v, w)) in enumerate(zip(sites[len(raw_names):], clauses), gate_start):
            target = new_rows if new else buckets[levels[site]]
            for tv, h in product(BITS, repeat=2):
                forbidden = (tv, h, 1-(tv & (h != (head > 0))))
                row = tuple(-k if bit else k for k, bit in zip((selectors[site], abs(head), g), forbidden))
                target.extend([row] * repeat)
            target.extend([(-g, v, w)] * repeat)

    work(range(1, p+1), original, old_sites, first_gate, False)
    work(range(p+1, raw+1), added, reserved, first_gate+m, True)
    for site, t in enumerate(selectors):
        buckets[levels[site]].extend([(t, -(first_reward+site))] * repeat)
    for u, v in selector_edges:
        buckets[min(levels[u], levels[v])].extend(
            [(-selectors[u], selectors[v]), (selectors[u], -selectors[v])] * (repeat*coupling))
    buckets[levels[0]].append((selectors[0],))
    if any(len(layer) < 2 for layer in buckets):
        raise ValueError("each distance layer needs two common labels for the cyclic order")
    ordered = [(d, row) for d, layer in enumerate(buckets) for row in layer[:-1]]
    ordered.extend((d, buckets[d][-1]) for d in reversed(range(len(buckets))))
    row_levels, old_rows = zip(*ordered)
    return PairedRings(tuple(range(1, p+1)), old_rows, old_rows+tuple(new_rows), selectors,
                       tuple(levels), row_levels+(0,)*len(new_rows), frozenset(reserved),
                       frozenset(old_sites), n)


def phase_score(stage, phase):
    """Integer between half and all of the canonical clamped mass at original strengths."""
    gas = stage.gas(phase)
    lower = stage.scale*stage.reference(phase)*(1-Fraction(1, 1 << stage.base.n))
    for _, _, lo, _ in chart_factors(gas, Fraction(1, 8*len(gas.host))):
        lower *= lo
    return -(-lower.numerator // lower.denominator)


def corrected_draw(old_ids, unpadded_draw, active_score, rng=None):
    """Draw from the old marginal with one rare, normalized padded-active correction."""
    rng = SystemRandom() if rng is None else rng
    if rng.randrange(1 << len(old_ids)):
        return unpadded_draw(rng)
    total, chosen = 0, None
    for bits in product(BITS, repeat=len(old_ids)):
        word = dict(zip(old_ids, bits))
        weight = active_score(word)
        if not isinstance(weight, int) or weight <= 0:
            raise ValueError("the conditional physical score must be a positive integer")
        total += weight
        if rng.randrange(total) < weight:
            chosen = word
    return chosen


def corrected_sampler(pair, spacer, unpadded_draw):
    """Use a supplied generator on bare_rows. Return a proposal on the original named bits."""
    def active_score(word):
        return phase_score(pair.clamped(word, spacer).stage, 1)

    def draw(rng=None):
        return corrected_draw(pair.old_ids, unpadded_draw, active_score, rng)
    return draw


def uniform_fallback_draw(old_ids, unpadded_draw, rng=None):
    """Use the supplied old-word generator or a rare uniformly random old word.

    For p old identifiers the uniform branch has probability 2**(-p).
    The wrapper consumes at most 2*p fair bits and calls unpadded_draw at most once.
    """
    rng = SystemRandom() if rng is None else rng
    if rng.getrandbits(len(old_ids)):
        return unpadded_draw(rng)
    return {v: rng.getrandbits(1) for v in old_ids}
