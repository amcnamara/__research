"""Classical affine readouts of two phase tables with one first incidence per column."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil

from estimating_fourier_agreement_from_paired_signed_star_queries import heavy_cosets
from listing_two_phase_words_with_conditional_walsh_queries import ConditionalPhaseLists, list_scalar
from quantum_source_fingerprint import character


class ForwardPartnerReader:
    """The first slopes form an unknown permutation. Both tables expose only forward bits."""

    def __init__(self, width, first_bit, second_bit):
        self.width = width
        self.tables = ConditionalPhaseLists(width, first_bit, second_bit)
        self.reads = Counter()
        self.first_row = cache(self._first_row)

    def _first_row(self, y):
        phase = self.tables.sign(True, y, 0)
        slope = sum((self.tables.sign(True, y, 1 << j) != phase) << j for j in range(self.width))
        self.reads['first slopes constructed'] += 1
        return slope, phase

    def find_partner(self, y, target, product, threshold, failure, rng):
        """Proposed displacements are certified by the first table before use."""
        for name, base in [('origin', 0), ('random base', rng.getrandbits(self.width))]:
            phase = product(base)
            candidate = sum((product(base ^ (1 << j)) != phase) << j for j in range(self.width))
            self.reads[name + ' proposals'] += 1
            if self.first_row(y ^ candidate)[0] == target:
                self.reads[name + ' partners'] += 1
                return y ^ candidate
        self.reads['Walsh product lists'] += 1
        hits = list_scalar(self.width, lambda v, _: product(v), threshold, failure, rng, exact=True)
        for displacement in hits:
            if self.first_row(y ^ displacement)[0] == target:
                self.reads['listed partners'] += 1
                return y ^ displacement
        self.reads['unmatched product lists'] += 1
        return None

    def sample_character(self, first_shift, second_shift, threshold, failure, rng, inverse=None):
        y = rng.getrandbits(self.width)
        u, phase = self.first_row(y)
        target = u ^ first_shift
        def product(v):
            return self.tables.sign(False,u,v) * self.tables.sign(False,target,v ^ second_shift)
        if not first_shift:
            partner = y
        elif inverse is None:
            partner = self.find_partner(y, target, product, threshold, failure, rng)
            if partner is None:
                return 0
        else:
            partner = inverse(target)
            self.reads['supplied inverse calls'] += 1
            if self.first_row(partner)[0] != target:
                raise ValueError('the supplied inverse disagrees with the forward slope')
        _, other_phase = self.first_row(partner)
        v = rng.getrandbits(self.width)
        return phase * other_phase * character(second_shift, partner) * character(y ^ partner,v) * product(v)

    def joint_labels(self, rows, offset, rho, rng, *, failure=Fraction(1,32), inverse=None):
        """List heavy values of the bitwise affine map with (first, second) row masks."""
        rows = tuple(rows)
        rho, failure = Fraction(rho), Fraction(failure)
        n = 1 << self.width
        if not (0 < rho <= 1 and 0 < failure < 1 and 0 <= offset < 1 << len(rows)):
            raise ValueError('invalid output, mass threshold or failure probability')
        if any(not (0 <= w < n and 0 <= t < n) for w, t in rows):
            raise ValueError('the affine row exceeds the address space')
        if failure < Fraction(1, 1 << 128):
            # Independent constant-confidence runs avoid underflow in the
            # existing floating-point prefix interface. A majority is wrong
            # only if half the runs fail; this costs at most 2^{-rounds}.
            rounds = (failure.denominator.bit_length() - failure.numerator.bit_length() + 2) | 1
            seen = Counter()
            for _ in range(rounds):
                seen.update(self.joint_labels(rows, offset, rho, rng, failure=Fraction(1,16), inverse=inverse))
            return {z for z, count in seen.items() if 2 * count > rounds}
        packed = [(w << self.width) | t for w, t in rows]
        def response(k, random):
            self.reads['character samples'] += 1
            return self.sample_character(k >> self.width, k & (n-1), float(rho/32),
                                         float(rho/32), random, inverse)
        # The existing prefix test has 32 log(A/failure)/rho^2 samples. Four
        # times that logarithm yields rho/8 sampling slack alongside partner bias.
        a = 4 * max(1,len(rows)) * ceil(2/rho)
        confidence = float(failure**4 / a**3)
        return {z ^ offset for z in heavy_cosets(packed, float(rho), confidence, response, rng)}
