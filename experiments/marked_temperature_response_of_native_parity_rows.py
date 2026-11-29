"""Exact coefficients linking received ordinary-clause energy to signed parity energy."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache

from sympy import Poly, Rational, Symbol, cancel, fraction

from check_sat_loss_at_five_row_junctions import clause_weight, print_native
from signed_pair_summaries_on_affine_sat import clauses_for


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


def cold_repetitions(decorated, activity):
    """Return a sufficient rationally certified repetition count at 0<t<1."""
    t = Fraction(activity)
    if not 0 < t < 1:
        raise ValueError("activity must lie strictly between zero and one")
    if t <= COLD:
        return 1
    good, bad, _, _ = parity_polynomials(decorated).evaluate(t)
    inverse = good/bad
    power = inverse.numerator.bit_length()-inverse.denominator.bit_length()
    if inverse.numerator < inverse.denominator << power:
        power -= 1
    if power:
        return (253+power-1)//power
    bound = 176/(1-1/inverse)
    return -(-bound.numerator//bound.denominator)


def repeated_native_rows(parities, decorated, repetitions):
    """Stream both native formats using one shared anchor and fresh private block names."""
    if not isinstance(repetitions, int) or repetitions < 1:
        raise ValueError("positive integer repetition count required")
    parities = tuple(parities)
    if not parities or any(len(scope) != 3 or len(set(scope)) != 3 or min(scope) < 1
                           or rhs not in (0, 1) for scope, rhs in parities):
        raise ValueError("expected proper signed parity rows on positive names")
    anchor = 1+max(max(scope) for scope, _ in parities)
    template_root, last, (template,) = print_native([(1, 2, 3)], decorated)
    first_private = anchor+1
    private_count = last-template_root
    for scope, rhs in parities:
        orbit = clauses_for((scope,), rhs)
        for _ in range(repetitions):
            for clause in orbit:
                names = (0, *clause, anchor, *range(first_private, first_private+private_count))
                yield from (tuple(names[abs(x)] if x > 0 else -names[-x] for x in row) for row in template)
                first_private += private_count


def signed_gap_threshold(decorated, activity, clauses, gates, parity_rows):
    """Ordinary-clause decision threshold when the repeated parity odds reach the cold value."""
    return mean_from_parity(decorated, activity, (4*gates+Fraction(3*clauses, 32))/parity_rows)
