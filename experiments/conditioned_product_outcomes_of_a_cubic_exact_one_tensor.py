"""Product-outcome bounds and explicit local filters for the cubic exact-one tensor."""

from fractions import Fraction
from math import prod, sqrt


def exact_one_output(matrices):
    """Return amplitudes in subset-mask order. Coefficients can be Gaussian integers or rationals."""
    return tuple(sum(prod(a[(mask>>j)&1][int(j==one)] for j,a in enumerate(matrices))
                     for one in range(3)) for mask in range(8))


def sharp_filter(shear,preferred=0):
    """Integral up to one rational scale, with the large atom at the requested singleton."""
    b = Fraction(shear)
    if b <= 0 or preferred not in range(3):
        raise ValueError("expected a positive shear and a singleton position")
    base = ((1,1),(-2*b/3,4*b/3))
    return tuple(base[::-1] if i == preferred else base for i in range(3))


def shear_loss(shear):
    b = Fraction(shear)
    return Fraction(16,27)*b**4+Fraction(256,729)*b**6


def universal_product_cap(kappa):
    k = Fraction(kappa)
    if k < 1:
        raise ValueError("a condition number must be at least one")
    return 1/(1+Fraction(16,27)/k**4)


def shear_at_cap(kappa):
    if kappa < 2:
        raise ValueError("the displayed real filter uses a cap of at least two")
    s = kappa+1/kappa
    return 2/(s+sqrt(s*s-40/9))


def prism_probabilities(clauses):
    """Each row lists the masses of its three singleton targets in common solution order."""
    if not clauses or any(len(row) != 3 or min(row) < 0 or sum(row) > 1 for row in clauses):
        raise ValueError("expected subprobabilities on the three prism solutions")
    return sum(prod(row[i] for row in clauses) for i in range(3))
