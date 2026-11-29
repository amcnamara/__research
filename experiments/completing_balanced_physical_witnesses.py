"""Lift uniform SAT witnesses to exact named draws of the seven-window physical compiler."""

from fractions import Fraction as Q
from functools import cache, lru_cache
from itertools import product
from math import ceil
from random import SystemRandom

from balanced_native_witnesses_from_seven_windows import (
    balanced_physical_layout, balanced_source, extend_word, precision_padding,
)
from bounded_activity_chart_choice import rooted_sets
from common_physical_table_on_a_universal_clause_graph import canonical_scopes, universal_program
from exact_padded_old_transfer import odds_coin
from known_parent_xor_gas import DispersedRing, WeightedGas
from native_witness_weights_on_the_common_template import registered_error
from passive_packet_perfect_sample import weighted_index
from physical_bias_on_sparse_matching_chains import named_indices, prepare_physical_draw
from sat_bit_from_ordered_neutral_cycles import GuardedCut
from truncating_physical_cycle_scores import support_log_terms
from xor_output_parity_path import ParityStage, from_parity_clauses


@cache
def guard_choices():
    """All maximizing three-helper words for each ordered, signed program row."""
    cut = GuardedCut([(1, 2, 3)], 1, 1)
    choices = {}
    for truth in product(range(2), repeat=3):
        options = []
        for helpers in product(range(2), repeat=3):
            bits = (0, 1, 0, *truth, *helpers)
            if cut.score(bits) == 9:
                options.append(helpers)
        choices[truth] = tuple(options)
    return choices


def literal_truth(word, literal):
    return ((word >> (abs(literal)-1)) & 1) ^ int(literal < 0)


class BalancedMaxima:
    """The actual six-row slots, stable sorted guard rows and unused old cycles."""

    def __init__(self, n, formula, tolerance=None):
        self.n = n
        self.tolerance = tolerance
        self.formula = tuple(tuple(row) for row in formula)
        self.padded = max(3, n+2)
        self.registers, rows = balanced_source(n, self.formula)
        declared = self.registers if tolerance is None else max(self.registers, precision_padding(tolerance))
        self.data = max(3, declared+2)
        self.program = universal_program(declared, rows)
        self.ordered = canonical_scopes(self.program)
        self.m = len(self.program)
        self.width = 6*self.m+2
        self.old = self.data+4*(self.m//6)

    def draw(self, witness, rng):
        """A uniform orientation conditional on this one original witness."""
        if not 0 <= witness < 1 << self.n or any(
                not any(literal_truth(witness, l) for l in clause) for clause in self.formula):
            raise ValueError("the original word must satisfy the supplied formula")
        padded = witness | (rng.getrandbits(self.padded-self.n) << self.n)
        raw = extend_word(self.padded, padded, rng.getrandbits(1))
        raw |= rng.getrandbits(self.data-self.registers) << self.registers
        label = bytearray(self.width)
        label[0] = 1
        label[2:2+self.data] = bytes((raw >> j) & 1 for j in range(self.data))
        table = guard_choices()
        for j in range(0, self.m, 6):
            first, second, enable = self.program[j:j+3]
            selector = abs(first[0])
            a, b, c = (literal_truth(raw, l) for l in (first[1], *second[1:]))
            s = int(enable[0] > 0)
            weights = [len(table[a, 1-s, d])*len(table[b, c, 1-d]) for d in range(2)]
            d = weighted_index(weights, rng)
            label[selector+1:selector+5] = (s, d, rng.getrandbits(1), rng.getrandbits(1))
        label[2+self.old:2+3*self.m] = bytes(rng.getrandbits(1) for _ in range(3*self.m-self.old))
        for j, row in enumerate(self.ordered):
            truth = tuple(label[abs(l)+1] ^ int(l < 0) for l in row)
            helper, left, right = rng.choice(table[truth])
            label[2+3*self.m+j] = helper
            at = 2+4*self.m+2*j
            label[at:at+2] = (left, right)
        return bytes(label)

    def is_maximum(self, label):
        if len(label) != self.width or label[:2] != b"\x01\x00":
            return False
        table = guard_choices()
        for j, row in enumerate(self.ordered):
            truth = tuple(label[abs(l)+1] ^ int(l < 0) for l in row)
            at = 2+4*self.m+2*j
            if (label[2+3*self.m+j], label[at], label[at+1]) not in table[truth]:
                return False
        return True

    def original_word(self, label):
        return sum(label[j+2] << j for j in range(self.n))


class UniformMaximumCorrection:
    """Each fresh maximum is exactly uniform. No count or output probabilities are supplied."""

    def __init__(self, width, maximum, is_maximum, envelope):
        self.width = width
        self.maximum = maximum
        self.is_maximum = is_maximum
        self.envelope = envelope

    def prepare_label_sampler(self, selector):
        def draw(rng):
            h = self.maximum(rng)
            while True:
                if rng.getrandbits(1):
                    x = self.maximum(rng)
                    scale = self.envelope
                else:
                    x = bytes(rng.getrandbits(1) for _ in range(self.width))
                    if self.is_maximum(x) or self.maximum(rng) != h:
                        continue
                    scale = Q(self.envelope, 1 << self.width)
                if x == h:
                    if rng.randrange(self.envelope) == 0:
                        return x
                else:
                    choose = selector(((x, 1), (h, scale)))
                    if odds_coin(lambda: choose(rng) == x, rng):
                        return x
        return draw


def uniform_from_physical(maxima, draw_label, selector, envelope):
    """Recover exactly uniform original witnesses from independent exact physical labels."""
    def maximum(rng):
        while True:
            x = draw_label(rng)
            if maxima.is_maximum(x):
                return x

    def draw(rng):
        h = maximum(rng)
        while True:
            x = maximum(rng)
            if x == h:
                accepted = rng.randrange(envelope) == 0
            else:
                choose = selector(((h, 1), (x, envelope)))
                accepted = odds_coin(lambda: choose(rng) == h, rng)
            if accepted:
                return maxima.original_word(x)
    return draw


def named_orientation(layout, bits):
    """Read the XOR of the 24 individually named outputs at the first site of every cycle."""
    prefix = layout.code.width+2
    return bytes(sum(bits[prefix+24*site+j] for j in range(24)) % 2
                 for site in layout.code.start[1:])


def insertion_bounds(gas, graph, v, width, peak):
    """Bound Z(G)/Z(G-v) via the Taylor coefficients supported on connected sets at v."""
    slope = 16*peak
    if not 0 < slope <= Q(1, 2) or width <= 0:
        raise ValueError("require a positive width and a closed-neighborhood bound at most 1/32")
    degree, tail = 0, 2*slope/(1-slope)
    while 2*tail > width:
        degree += 1
        tail *= slope
    logarithm = [Q(0)]*(degree+1)
    term = support_log_terms(gas.ports, gas.activity, degree)
    for part, _ in rooted_sets(gas.ports, graph, v, degree):
        logarithm = [a+b for a, b in zip(logarithm, term(part))]
    series = [Q(1)]
    for j in range(1, degree+1):
        series.append(sum(i*logarithm[i]*series[j-i] for i in range(1, j+1))/j)
    value = sum(series)
    return max(Q(1), value-tail), value+tail


class GrowingGas(WeightedGas):
    """Use the strengthened boundary envelope for counts, retaining the original birth rates."""
    def __init__(self, gas, n, penalty, coupling):
        super().__init__(gas.ports, gas.rates, gas.activity, gas.thin)
        selector = penalty**max(1, 2*coupling//5-5) if n > 1 else Q(0)
        rates = [selector]*n + list(gas.rates[n:])
        self.peak = max(rates[v] + sum(rates[u] for u in neighbors)
                        for v, neighbors in enumerate(gas.ports))

    def bounds(self, graph, root, relative_width):
        if 0 < self.peak <= Q(1, 32):
            return insertion_bounds(self, graph, root, relative_width, self.peak)
        return super().bounds(graph, root, relative_width)


class GrowingOutputRing(DispersedRing):
    def make_chart(self, b):
        empty, gas = super().make_chart(b)
        return empty, GrowingGas(gas, self.n, self.penalty, self.spacer)


class GrowingParityStage(ParityStage):
    """Only for the registered physical path with equality and spacer strengths equal."""
    def gas(self, b):
        return GrowingGas(super().gas(b), self.base.n, self.base.penalty, self.base.spacer)

    def prepare_full_sampler(self):
        return super().prepare_full_sampler(ring_type=GrowingOutputRing)


def balanced_orientation_sampler(maxima, retained, law):
    """Complete the sampled orientation with its exact conditional on the explicitly printed body."""
    layout, bounds = balanced_physical_layout(maxima.n, maxima.formula, retained, tolerance=maxima.tolerance)
    clauses = [layout.row(j) for j in range(layout.ring.total)]
    path = from_parity_clauses(clauses, bounds['spacer'], layout.demand_after, {})
    order = named_indices(path, ((j+1, j+2) for j in range(layout.code.width)))

    @lru_cache(maxsize=4)
    def fixed(label):
        sites = layout.code.word(b"\x00"+label)
        pins = {path.stage.scopes[i]: z for i, z in zip(order, sites, strict=True)}
        return GrowingParityStage(path.stage.source, pins)

    return prepare_physical_draw(law, fixed, path.body)


def balanced_full_sampler(n, formula, retained, witness, *, tolerance=None):
    """Prepare an exact full sampler from an independent uniform witness generator."""
    maxima = BalancedMaxima(n, formula, tolerance)
    error = registered_error(maxima.m, retained)[1] if tolerance is None else Q(tolerance)/8
    envelope = 4 << ceil(2*error)
    law = UniformMaximumCorrection(maxima.width, lambda rng: maxima.draw(witness(rng), rng),
                                   maxima.is_maximum, envelope)
    return balanced_orientation_sampler(maxima, retained, law)


def affine_chain(cells):
    """A connected ternary XOR path with cells+1 independent uniform witness bits."""
    if type(cells) is not int or cells < 1:
        raise ValueError("the affine chain needs at least one cell")
    rows = []
    for i in range(cells):
        scope = (2*i+1, 2*i+2, 2*i+3)
        for a, b in product(range(2), repeat=2):
            rows.append(tuple(-j if z else j for j, z in zip(scope, (a, b, 1 ^ a ^ b))))

    def sample(rng=None):
        rng = SystemRandom() if rng is None else rng
        head = rng.getrandbits(1)
        word = head
        for i in range(cells):
            increment = rng.getrandbits(1)
            head ^= increment
            word |= increment << (2*i+1)
            word |= head << (2*i+2)
        return word

    return 2*cells+1, rows, sample
