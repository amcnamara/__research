"""Compute two-spacer fields and local error bounds on the fixed-syndrome physical path."""

from fractions import Fraction as F
from functools import cache
from itertools import product

from crossed_control_rows_on_the_xor_path import chart_remainder
from interior_selector_marginal import private


@cache
def left_law(truth):
    rows = [sum(row) for row in private(truth)]
    return tuple(F(w, sum(rows)) for w in rows)


@cache
def singleton(a, b):
    if not a:
        return F(1, 3)
    return sum(x*y for x, y in zip(left_law(a), left_law(b)))


@cache
def adjacent_covariance(a, b, c):
    if not a or not b:
        return F(0)
    together = sum(x*y*z for x, y, z in zip(left_law(a), left_law(b), left_law(c)))
    return together-singleton(a, b)*singleton(b, c)


def log_coefficients(truths):
    """First two log coefficients at fixed work values in a cyclic list of ordinary letters."""
    if len(truths) < 3:
        raise ValueError("at least three cyclic letters are needed for distinct adjacent pairs")
    linear = quadratic = F(0)
    for i, c in enumerate(truths):
        a, b = truths[i-2], truths[i-1]
        h = singleton(b, c)
        linear += h
        quadratic += adjacent_covariance(a, b, c)-h*h/2
    return linear, quadratic


def local_change(a, b, distance):
    """Move two ordinary controls from distance three to distance one or two."""
    if distance not in (1, 2):
        raise ValueError("use one or two spacers between the controls")
    ordinary = (a, 1, 1, b, 1, 1)
    changed = (a,)+(1,)*(distance-1)+(b,)+(1,)*(5-distance)
    return tuple(x-y for x, y in zip(log_coefficients(changed), log_coefficients(ordinary)))


PAIR_LINEAR, PAIR_QUADRATIC = local_change(0, 0, 1)
_, SPACED_QUADRATIC = local_change(0, 0, 2)


def local_remainder(repeat, coupling, spacer):
    """Bound per changed physical parity after retaining both homogeneous spacer orders."""
    theta, zeta, _ = chart_remainder(repeat, coupling, spacer)
    xi = F(1, 2**(96*(2*coupling//5-5)))
    delta = 120*xi+1008*repeat*theta
    return theta, zeta, delta, 512*xi+128*delta*zeta**2


def pair_quadratic(marginals, repeats):
    """Second-order signed-edge bonus at specified even/odd native loss distributions."""
    mean = [sum(v*p for v, p in law.items()) for law in marginals]
    square = [sum(v*v*p for v, p in law.items()) for law in marginals]
    var = [s-m*m for s, m in zip(square, mean)]
    slope = singleton(0, 1)+singleton(1, 0)-2*singleton(1, 1)
    def term(u, v):
        product_mean = mean[u]*mean[v]
        baseline_covariance = repeats*slope*(var[u]*mean[v]+mean[u]*var[v])
        return (PAIR_QUADRATIC*product_mean+PAIR_LINEAR*baseline_covariance
                + PAIR_LINEAR**2*(square[u]*square[v]-product_mean**2)/2)
    return sum((1 if a == b else -1)*term(a, b) for a, b in product((0, 1), repeat=2))
