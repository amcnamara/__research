"""Coherent equality, public Walsh reflections and exact correction on the named witness."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import gcd, lcm

from check_sat_loss_at_five_row_junctions import literal_masks
from coherent_sign_reads_for_a_hidden_witness import PrintedTagOracle, TagInterrogation
from heralded_parity_queries import walsh
from one_hidden_witness_and_latin_source_operations import OutlierCorrection, outlier_word
from passive_packet_perfect_sample import weighted_index


def rotations(h, limit):
    """Good and bad amplitudes divided by their initial values."""
    if not 0 < h <= 1 or limit < 0:
        raise ValueError("supply a positive initial hit and a nonnegative point budget")
    good, bad = F(1), F(1)
    for step in range(limit+1):
        yield step, good, bad
        good, bad = ((1-2*h)*good + 2*(1-h)*bad, (1-2*h)*bad - 2*h*good)


def optimal_hit(h, points):
    for _, good, bad in rotations(h, points):
        if h == 1 or bad <= 0:
            return F(1)
    return h*good**2


def rotations_for_target(h, points, target):
    """An unadjusted circuit attaining the minimum guide price at a target of at most half."""
    if not 0 < target <= F(1, 2):
        raise ValueError("the rare witness threshold must be in (0, 1/2]")
    for step, good, _ in rotations(h, points):
        hit = h*good**2
        if hit >= target:
            break
    return step, hit


def reflect_degree(state, reads):
    """Integer numerator of the reflection. Its denominator is the cube size."""
    coefficients = walsh(state)
    for mask in range(len(coefficients)):
        if mask.bit_count() > reads:
            coefficients[mask] *= -1
    return walsh(coefficients)


class PrintedPointAccess(PrintedTagOracle):
    """Literal bit oracle and a separate clean reversible checker for whole candidate tags."""

    def __init__(self, rows, base_rows, base_sites, cells):
        super().__init__(rows, base_rows, base_sites)
        self.cells = cells
        self.clauses = literal_masks(rows)
        self.point_calls = 0
        self.basis_row_evaluations = 0
        self._truth = {}

    def basis_xor(self, tag, answer):
        """Compute every failure bit, use their zero test, then uncompute the scratch."""
        word = outlier_word(self.base_sites, self.cells, tag)
        scratch = 0
        for j, (positive, negative) in enumerate(self.clauses):
            failed = not (word & positive) and (word & negative) == negative
            scratch ^= int(failed) << j
        result = answer ^ int(scratch == 0)
        for j in reversed(range(len(self.clauses))):
            positive, negative = self.clauses[j]
            failed = not (word & positive) and (word & negative) == negative
            scratch ^= int(failed) << j
        self.basis_row_evaluations += 2*len(self.clauses)
        assert scratch == 0
        return result

    def mark(self, state):
        """One coherent phase call. Cache literal truth tables only inside the simulator."""
        self.point_calls += 1
        for tag in range(len(state)):
            if tag not in self._truth:
                self._truth[tag] = self.basis_xor(tag, 0)
            if self._truth[tag]:
                state[tag] *= -1


class CoherentPointWitness(OutlierCorrection):
    """Interrogate the signs once, rotate to the target threshold, and certify one report."""

    def __init__(self, base_sites, cells, witness_count, reads, points):
        super().__init__(base_sites, cells, witness_count, reads, 1)
        self.circuit = TagInterrogation(cells, reads)
        self.steps, self.coverage = rotations_for_target(self.circuit.hit, points, self.target)
        self.probes = 1
        self.identify = self.coverage == 1

    def amplitudes(self, access):
        state = self.circuit.amplitudes(access)
        for _ in range(self.steps):
            access.mark(state)
            state = reflect_degree(state, self.reads)
        return state

    def inspect(self, access, point_test, rng):
        state = self.amplitudes(access)
        tag = weighted_index([a*a for a in state], rng)
        word = outlier_word(self.base_sites, self.cells, tag)
        return word if point_test(word) else None


def squares(amount):
    """Express a nonnegative integer as at most twice its bit length many squares."""
    result = []
    for i in range(amount.bit_length()):
        if amount >> i & 1:
            result.extend([1 << (i//2)] * (1+(i % 2)))
    return result


@dataclass(frozen=True)
class SaturationPlan:
    steps: int
    idle: int
    seed: tuple
    difference: tuple

    @property
    def denominator(self):
        return sum(a*a for a in self.difference) or 1

    def align(self, values):
        """Householder map on the high-frequency ancillary vector."""
        dot = sum(a*b for a, b in zip(values, self.difference))
        scale = F(2*dot, self.denominator)
        return [a-scale*b for a, b in zip(values, self.difference)]

    def entry(self, i, j):
        """Common-denominator numerator for the low/high-controlled public rational gate."""
        size = len(self.seed)
        value = self.denominator if i == j else 0
        if i >= size and j >= size:
            value -= 2*self.difference[i-size]*self.difference[j-size]
        return value

    def herald_probability(self):
        size = 2*len(self.seed)
        rank_size = 1 << (self.denominator-1).bit_length()
        return F(self.denominator, size*rank_size)**2


def saturation_plan(h, points):
    """Finite-gate certainty correction using a logarithmic-size integer branch register."""
    if h == 1:
        return SaturationPlan(0, 1, (1,), (0,))
    for step, good, bad in rotations(h, points):
        if bad <= 0:
            break
    else:
        raise ValueError("the point budget is below the certainty threshold")
    low = h*good + (1-h)*bad
    high = h*(good-bad)
    active_mass = h/high**2
    assert 0 < active_mass <= 1
    idle = squares(active_mass.denominator-active_mass.numerator)
    active = squares(active_mass.numerator)
    seed = idle+active
    size = 1 << (len(seed)-1).bit_length()
    seed.extend([0]*(size-len(seed)))
    u = [a if j < len(idle) else low*a for j, a in enumerate(seed)]
    v = [0 if j < len(idle) else high*a for j, a in enumerate(seed)]
    assert sum(a*a for a in u) == sum(a*a for a in v) == h*sum(a*a for a in seed)
    delta = [F(y-x) for x, y in zip(u, v)]
    scale = lcm(*(a.denominator for a in delta))
    ints = [int(a*scale) for a in delta]
    common = gcd(*ints) or 1
    plan = SaturationPlan(step, len(idle), tuple(seed), tuple(a//common for a in ints))
    assert plan.align(v) == u
    return plan
