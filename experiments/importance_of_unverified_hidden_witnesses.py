"""Optimal unverified-tag proposal under a mean guide budget, with exact algebraic coins."""

from fractions import Fraction as F
from math import isqrt

from completing_balanced_physical_witnesses import BalancedMaxima, balanced_orientation_sampler, literal_truth
from one_hidden_witness_and_latin_source_operations import outlier_word
from passive_packet_perfect_sample import coin


class UnverifiedTagProposal:
    def __init__(self, base_sites, circuit, common_size, rare, mean_budget=0):
        if not 1 <= base_sites <= circuit.cells or common_size < 1 or not 0 < rare <= 1 or mean_budget < 0:
            raise ValueError("expected a nonempty covered base, positive guide mass and nonnegative mean cap")
        self.base_sites, self.circuit = base_sites, circuit
        self.p, self.h = F(1, common_size+1), circuit.hit
        self.rare = F(rare)
        self.reveal = min(self.p, self.rare*F(mean_budget)) if self.h < 1 else F(0)
        self.use_guesses = self.guess_above(F(0))

    def guess_above(self, quantile):
        """Exact comparison of a rational with the optimal conditional guess probability."""
        if not 0 <= quantile <= 1:
            raise ValueError("expected a unit quantile")
        p, h, z = self.p, self.h, self.reveal
        left_squared = p*p*(1-quantile)**2*h
        right = (1-p)*(h*quantile+z/(1-z))
        return left_squared > right*right

    def guess_coin(self, rng):
        if not self.use_guesses:
            return False
        prefix, denominator = 0, 1
        while True:
            prefix = 2*prefix+rng.getrandbits(1)
            denominator *= 2
            if self.guess_above(F(prefix+1, denominator)):
                return True
            if not self.guess_above(F(prefix, denominator)):
                return False

    def moment_parts(self):
        """Return rational a,b such that the exact optimum is a+b sqrt(h)."""
        p, h, z = self.p, self.h, self.reveal
        if not self.use_guesses:
            return (1-p)**2/(1-z)+p*p/z, F(0)
        capacity = h+(1-h)*z
        return ((1-p)**2*h+p*p)/capacity, 2*p*(1-p)/capacity

    def moment_interval(self, precision):
        if precision < 0:
            raise ValueError("expected a nonnegative binary precision")
        a, b = self.moment_parts()
        denom = 1 << precision
        root = isqrt((self.h.numerator*denom**2)//self.h.denominator)
        return a+b*F(root, denom), a+b*F(root+1, denom)

    def draw(self, common_draw, guide_draw, oracle, rng):
        if self.reveal and coin(self.reveal, rng):
            while True:
                word = guide_draw(rng)
                if word >> self.base_sites & 1:
                    return word
        if self.guess_coin(rng):
            tag = self.circuit.measure(oracle, rng)
            return outlier_word(self.base_sites, self.circuit.cells, tag)
        return common_draw(rng)


class PreservedReportOrientations:
    """After freezing the original report, fill valid and invalid reports on the actual template."""

    def __init__(self, maxima, report):
        self.maxima, self.report = maxima, report

    def prepare_label_sampler(self, selector):
        def draw(rng):
            maximum = self.maxima
            if rng.getrandbits(maximum.m) == 0:
                return bytes(rng.getrandbits(1) for _ in range(maximum.width))
            word = self.report(rng)
            if not 0 <= word < 1 << maximum.n:
                raise ValueError("the named report exceeds the original raw sites")
            if all(any(literal_truth(word, v) for v in row) for row in maximum.formula):
                return maximum.draw(word, rng)
            label = bytearray(maximum.width)
            label[2:2+maximum.n] = bytes(word >> i & 1 for i in range(maximum.n))
            return bytes(label)
        return draw


def physical_report_proposal(sites, rows, retained, report):
    maximum = BalancedMaxima(sites, rows)
    law = PreservedReportOrientations(maximum, report)
    return balanced_orientation_sampler(maximum, retained, law)
