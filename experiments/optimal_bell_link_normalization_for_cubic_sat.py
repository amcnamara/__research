"""Exact dual and diagonal-gauge certificates for normalized cubic SAT link contractions."""

from fractions import Fraction
from math import lcm, prod


def occurrence_lists(rows):
    edges = [[] for _ in rows]
    for j, clause in enumerate(rows):
        if len(clause) != 3 or len(set(clause)) != 3:
            raise ValueError("clauses must have three distinct variables")
        for v in clause:
            if not 0 <= v < len(rows):
                raise ValueError("variable outside the input")
            edges[v].append((v,j))
    if any(len(group) != 3 for group in edges):
        raise ValueError("each variable must occur three times")
    return edges


def dual_norm_power(rows, amplitudes_sq, choices_sq, p):
    """Return d and exp(d F(p)), an exact lower bound on the d-th norm-squared power."""
    edges = occurrence_lists(rows)
    p = tuple(map(Fraction, p))
    if len(amplitudes_sq) != len(rows):
        raise ValueError("one amplitude per variable is required")
    if (len(p) != len(rows) or any(not 0 <= x <= 1 for x in p)
            or any(sum(p[v] for v in clause) != 1 for clause in rows)):
        raise ValueError("expected a feasible fractional exact cover")
    d = lcm(*(x.denominator for x in p))
    lower = Fraction(1)
    for v, group in enumerate(edges):
        local = [Fraction(amplitudes_sq[v]), *(Fraction(choices_sq[e]) for e in group)]
        if min(local) <= 0:
            raise ValueError("squared activities must be positive")
        weight = prod(local)
        k = int(d*p[v])
        lower *= weight**k / (p[v]**(4*k)*(1-p[v])**(d-k))
    return d, lower


def open_norm_sq(rows, amplitudes_sq, choices_sq, edge_scales_sq):
    edges = occurrence_lists(rows)
    if (len(amplitudes_sq) != len(rows) or any(a <= 0 for a in amplitudes_sq)
            or any(min(edge_scales_sq[e], choices_sq[e]) <= 0 for group in edges for e in group)):
        raise ValueError("one positive squared scale and activity per term is required")
    eq = prod(1+Fraction(amplitudes_sq[v])*prod(Fraction(edge_scales_sq[e]) for e in group)
              for v, group in enumerate(edges))
    one = prod(sum(Fraction(choices_sq[v,j])/edge_scales_sq[v,j] for v in clause)
               for j, clause in enumerate(rows))
    return eq*one


def balanced_instance(rows, p, choices_sq, clause_norms):
    """Plant a specified fractional optimum, with exact squared activities and scales."""
    edges = occurrence_lists(rows)
    p = tuple(map(Fraction, p))
    if (len(p) != len(rows) or any(not 0 < x < 1 for x in p)
            or any(sum(p[v] for v in clause) != 1 for clause in rows)):
        raise ValueError("expected a strictly interior fractional cover")
    if (len(clause_norms) != len(rows) or any(x <= 0 for x in clause_norms)
            or any(choices_sq[e] <= 0 for group in edges for e in group)):
        raise ValueError("the clause norms and squared activities must be positive")
    scales = {(v,j):Fraction(choices_sq[v,j])/(p[v]*clause_norms[j])
              for j,clause in enumerate(rows) for v in clause}
    active = [p[v]/((1-p[v])*prod(scales[e] for e in group))
              for v,group in enumerate(edges)]
    return active, scales


def capped_prism_mask(m, condition_number):
    """Best success when variable parities directly specify a cover on the 3-word prism."""
    k = Fraction(condition_number)
    if m < 6 or m % 6 or k < 1:
        raise ValueError("expected a positive multiple of six and a condition number at least one")
    r = k**-6
    x = r**(m//3)
    return max(3*x, 1+2*x*x)/(1+r)**m
