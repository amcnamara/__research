"""Full physical sampling and deterministic relative counts from a sparse feasible syndrome."""

from fractions import Fraction as F
from math import prod
from random import SystemRandom

from affine_physical_xor_path import local_interval
from passive_packet_perfect_sample import coin
from sampling_zero_valid_physical_parity_tables import ObservedParityPath, checked_tables, table_index
from xor_output_parity_path import from_parity_clauses


def minimum_feasible_word(width, tables, pins=None, maximum_weight=None):
    """Find a shortest feasible support on the free edges. None means none within the budget."""
    tables = checked_tables(width, tables)
    pins = {} if pins is None else pins
    if any(e not in range(width) or b not in (0, 1) for e, b in pins.items()):
        raise ValueError("invalid parity pin")
    fixed = sum(1 << e for e in pins)
    start = sum(b << e for e, b in pins.items())
    limit = width-len(pins) if maximum_weight is None else maximum_weight
    if limit < 0:
        raise ValueError("the support budget must be nonnegative")
    for budget in range(min(width-len(pins), limit)+1):
        stack = [start]
        while stack:
            word = stack.pop()
            failed = next((scope for scope, allowed in tables
                           if not (allowed >> table_index(scope, word)) & 1), None)
            if failed is None:
                return word
            if (word & ~fixed).bit_count() < budget:
                for edge in reversed(failed):
                    bit = 1 << edge
                    if not (fixed | word) & bit:
                        stack.append(word | bit)
    return None


def extrapolate_mass(degree, cap, epsilon, interval):
    """Enclose P(1) from relative enclosures of P(t) for a nonnegative-coefficient polynomial."""
    cap, epsilon = F(cap), F(epsilon)
    if degree < 0 or not 0 < cap <= 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid degree, fugacity cap or relative accuracy")
    if not degree or cap == 1:
        return interval(cap, epsilon)
    nodes = [cap*F(degree+i, 2*degree) for i in range(degree+1)]
    weights = [prod((1-y)/(x-y) for y in nodes if y != x) for x in nodes]
    accuracy = epsilon/(4*sum(map(abs, weights)))
    lower = upper = F(0)
    for x, weight in zip(nodes, weights):
        lo, hi = interval(x, accuracy)
        if weight < 0:
            lo, hi = hi, lo
        lower += weight*lo
        upper += weight*hi
    return lower, upper


class DampedParityPath:
    """Recover the original mass and full draw from a polynomial in the marked flip weight."""

    def count_interval(self, epsilon):
        if self.path is None:
            return F(0), F(0)
        return extrapolate_mass(self.weight, self.cap, epsilon,
                                lambda t, eta: self.path.count_interval(eta, t))

    def observation_probability(self, epsilon):
        if self.path is None:
            return F(0), F(0)
        eta = F(epsilon)/4
        lo, hi = self.count_interval(eta)
        base_lo, base_hi = local_interval(self.local.stage, eta)
        return F(lo, base_hi), min(F(1), F(hi, base_lo))

    def atom_probability(self, parents, completion, epsilon):
        if self.path is None:
            raise ValueError("empty evidence has no conditional distribution")
        st = self.path.local.stage
        word = self.path.word_from_work(completion[1])
        if not self.path.accepts(word):
            return F(0), F(0)
        mass = st.atom_weight(parents, completion)
        lo, hi = self.count_interval(epsilon)
        return F(mass, hi), min(F(1), F(mass, lo))

    def prepare_sampler(self):
        if self.path is None:
            raise ValueError("empty evidence has no conditional distribution")
        path = self.path
        draw_word = path.prepare_word_sampler(self.cap)

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                word = draw_word(rng)
                kept = (path.damped_sites & ~(word ^ path.baseline)).bit_count()
                if coin(self.cap**kept, rng):
                    return self.local.body.named_draw(*path.fixed(word).prepare_full_sampler()(rng))
        return draw


class ShortSupportParityPath(DampedParityPath):
    """The optional center is any feasible word; by default find one of minimum free weight."""

    def __init__(self, local, tables, *, center=None):
        self.local = local
        width = len(local.stage.edge_groups)
        tables = checked_tables(width, tables)
        pins = {e: b for e, b in enumerate(local.stage.targets[:width]) if b is not None}
        if center is None:
            center = minimum_feasible_word(width, tables, pins)
        self.path = None
        if center is None:
            return
        path = ObservedParityPath(local, tables, reference_word=center)
        if not path.accepts(center):
            raise ValueError("the supplied center violates a table or parity pin")
        self.path = path
        self.weight = path.removable.bit_count()
        self.cap = F(1)
        if self.weight:
            neighbors = max(len([u for u in path.ports[v] if u >= path.physical_count])
                            for v in path.vertex.values())
            site_rate = F(1, 16*max(2, neighbors+1))
            self.cap = min(F(1), *(site_rate*r for phase in (0, 1)
                                   for e, r in zip(path.free, path.odd_odds(phase))
                                   if path.removable & (1 << e)))


def from_short_support_clauses(clauses, spacer, demand_after, tables, parent_pins=None, parity_pins=None,
                               demand_step=None):
    """Each table scope lists unordered pairs of original printed parent IDs."""
    local = from_parity_clauses(clauses, spacer, demand_after, parity_pins or {}, parent_pins, demand_step)
    st, body = local.stage, local.body
    index = {frozenset(body.parent_ids[j] for j in st.scopes[i]): i for i in range(len(st.edge_groups))}
    observations = [(tuple(index[frozenset(pair)] for pair in scope), allowed) for scope, allowed in tables]
    return ShortSupportParityPath(local, observations)
