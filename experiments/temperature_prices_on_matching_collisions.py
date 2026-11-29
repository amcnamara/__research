"""Exact rational prices and sufficient repetition budgets on the sign-balanced thermal compiler."""

from fractions import Fraction
from math import ceil

from parity_scores_at_five_row_junctions import thermal_table


class TemperaturePrices:
    def __init__(self, t, decorated):
        self.t = Fraction(t)
        if not 0 < self.t < 1:
            raise ValueError("the positive-temperature prices require 0 < t < 1")
        self.hs = thermal_table(decorated, self.t)
        h0, h1, h2, h3 = self.hs
        self.odd = h1**3 * h3
        self.r = h0*h2**3/self.odd
        self.d = h0*h1/(h2*h3)

    def channel(self, repeats):
        if type(repeats) is not int or repeats < 1:
            raise ValueError("a channel needs a positive integer repeat count")
        residual = self.r**repeats
        b = 2*residual/(1 + residual**2)
        return self.odd**(2*repeats)*(1 + residual**2), b, b**2

    def legal_orientation_odds(self, gates, reference_repeats):
        return self.d**reference_repeats * self.r**(440*gates)

    def budgets(self, gates, bits=8, pin_reference=False):
        """Ensure absolute normalized counting error <=2^-bits without computing tiny powers."""
        if type(gates) is not int or gates < 1 or type(bits) is not int or bits < 1:
            raise ValueError("expected positive integers for gates and accuracy bits")
        h0, h1, h2, h3 = self.hs
        ratio = h3**1348 / (h0**4*h1**1332*h2**12)
        # The ceiling of log2(ratio), where ratio >= 1 by literal monotonicity.
        exponent = max(0, ratio.numerator.bit_length() - ratio.denominator.bit_length())
        ceiling = exponent + (ratio > (1 << exponent))
        entropy = (318+ceiling)*gates + 2
        block = ceil(1/(1-self.r))
        repeats = max(2*gates+1, block*((entropy+bits+5+int(pin_reference))//2))
        reference = ceil(1/(1-self.d))*(bits+1) if pin_reference else 1
        return repeats, reference

    def one_list_normalizer(self, gates, wires, pairs, repeats, reference_repeats, both=True):
        """Factors of the complete physical weight of one list; powers are kept separate."""
        h0, h1, h2, h3 = self.hs
        normalizer, b, _ = self.channel(repeats)
        size = 1792*gates + 24*repeats*pairs + 4*reference_repeats
        factors = [
            (2, size + 3 + 3*gates+wires+1),
            (normalizer**3*b, pairs),
            (h1*h2**2*h3, reference_repeats),
            (h0**4*h1**1332*h2**12*h3**444, gates),
        ]
        if both:
            factors.append((1+self.legal_orientation_odds(gates, reference_repeats), 1))
        return factors

    def single_site_bias_bound(self, repeats):
        """Bound the bias of any naked parity without forming its large rational odds."""
        if type(repeats) is not int or repeats < 1:
            raise ValueError("expected a positive channel repeat count")
        field = 32*(self.hs[3]/self.hs[0] - 1)
        channel = repeats*(1-self.r)/self.r
        return min(Fraction(1, 2), (field + 32*93*channel**2)/4)
