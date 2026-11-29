"""Exact coefficients linking received ordinary-clause energy to signed parity energy."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache

from sympy import Poly, Rational, Symbol, cancel, fraction

from check_sat_loss_at_five_row_junctions import clause_weight


T = Symbol("t")
COLD = Fraction(1, 1 << 256)


@dataclass(frozen=True)
class ParityPolynomials:
    blocks: tuple
    good: Poly
    bad: Poly
    numerator: Poly
    denominator: Poly

    def evaluate(self, activity):
        """Return good/bad orbit weights, good conditional loss and the signed contrast."""
        t = Fraction(activity)
        if t <= 0:
            raise ValueError("positive rational activity required")
        x = Rational(t.numerator, t.denominator)
        good = Fraction(self.good.eval(x))
        bad = Fraction(self.bad.eval(x))
        mean = t*Fraction(self.good.diff().eval(x))/good
        contrast = (1-t)**3*Fraction(self.numerator.eval(x))/Fraction(self.denominator.eval(x))
        return good, bad, mean, contrast


@cache
def parity_polynomials(decorated):
    """Construct and certify the reduced rational response from the literal transfer tables."""
    blocks = tuple(Poly(2*clause_weight((1,)*j+(0,)*(3-j), T, decorated), T)
                   for j in range(4))
    h0, h1, h2, h3 = blocks
    good, bad = h1**3*h3, h0*h2**3
    signal = Poly(T, T)*(bad.diff()*good-good.diff()*bad)
    vanishing = Poly((1-T)**3, T)
    den = vanishing*good*bad
    terms = fraction(cancel(signal.as_expr()/den.as_expr()))
    p, q = (Poly(term, T) for term in terms)
    assert q.nth(0) > 0 and signal*q == den*p
    assert all(c > 0 for poly in (p, q) for c in poly.all_coeffs())
    decreasing = p*q.diff()-p.diff()*q
    assert all(c > 0 for c in decreasing.all_coeffs())
    assert p.nth(0) == q.nth(0) and 4*p.eval(1) == q.eval(1)
    assert good.eval(1) == bad.eval(1)
    return ParityPolynomials(blocks, good, bad, p, q)


def mean_from_parity(decorated, activity, wrong_fraction):
    """Expected fraction of failed ordinary clauses on an exactly completed raw law."""
    probability = Fraction(wrong_fraction)
    if not 0 <= probability <= 1:
        raise ValueError("invalid parity failure probability")
    _, _, baseline, contrast = parity_polynomials(decorated).evaluate(activity)
    return (baseline+contrast*probability)/(4*(19+6*decorated))
