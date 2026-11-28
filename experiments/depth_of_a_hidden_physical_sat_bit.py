"""Bound the physical color-log tail at a Boolean word and print the SAT decision at growing depth."""

import argparse
import json
import sys
from fractions import Fraction as F
from math import isqrt

from fields_at_a_given_spacer_order import color_series, normalize_log
from sat_bit_beyond_a_fixed_spacer_order import ProtectedCutOrder, strengths_for_site_budget
from sat_bit_from_ordered_neutral_cycles import GuardedCut, NeutralCutCycles
from crossed_control_rows_on_the_xor_path import PrintedXorRing


def color_tail(rows, theta, degree):
    """Absolute pointwise log error after the common scalar spacer degree, including the demand."""
    theta = F(theta)
    if rows < 1 or type(degree) is not int or degree < 0 or not 0 <= theta < F(1,48):
        raise ValueError("expected positive row count, nonnegative degree, and fugacity below 1/48")
    scaled = 48*theta
    return F(rows,12)*scaled**(degree+1)/(1-scaled)


def depth_for_color_error(rows, theta, tolerance):
    tolerance = F(tolerance)
    if tolerance <= 0:
        raise ValueError("the log error budget must be positive")
    if color_tail(rows,theta,0) <= tolerance:
        return 0
    lo,hi = 0,1
    while color_tail(rows,theta,hi) > tolerance:
        lo,hi = hi,2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if color_tail(rows,theta,mid) <= tolerance:
            hi = mid
        else:
            lo = mid
    return hi


def boolean_score(letters, theta, degree, *, probe=None, demand=None):
    """Return the exact closed mass and a rational exponent for the truncated word weight."""
    theta = F(theta)
    series = color_series(letters,degree,probe=probe,demand=demand)
    log_coefficients = normalize_log(series)
    exponent = F(0)
    for c in reversed(log_coefficients[1:]):
        exponent = theta*(c+exponent)
    return series[0],exponent


def growing_order(clauses):
    """Choose the retained degrees on a uniform polynomial-size SAT reduction."""
    if type(clauses) is not int or clauses < 1:
        raise ValueError("the clause count must be a positive integer")
    bits = clauses.bit_length()
    distance = max(2,isqrt(bits//(1+bits.bit_length())))
    return distance-1


def sharp_strengths(retained, alpha, occurrence):
    """Require both the physical SAT gap and a pointwise truncation error at most one per clause."""
    if type(occurrence) is not int or occurrence < 1:
        raise ValueError("the occurrence bound must be a positive integer")
    return sharp_site_strengths(retained,alpha,100+12*occurrence)


def sharp_site_strengths(retained, alpha, sites_per_clause):
    bounds = strengths_for_site_budget(retained,alpha,sites_per_clause)
    while True:
        a,j,R = bounds['repeats'],bounds['coupling'],bounds['replication']
        rows_per_clause = 145*(6+8*j)*a*sites_per_clause*R
        theta = F(3,1024**(j+1)-1)
        tail = color_tail(rows_per_clause,theta,retained+1)
        if tail <= 1:
            return dict(**bounds,theta=theta,rows_per_clause=rows_per_clause,tail_per_clause=tail)
        bounds = strengths_for_site_budget(retained,alpha,sites_per_clause,j+5)


def growing_layout(clauses, alpha, occurrence):
    retained = growing_order(len(clauses))
    bounds = sharp_strengths(retained,alpha,occurrence)
    cut = GuardedCut(clauses,alpha,occurrence)
    code = NeutralCutCycles(cut,bounds['replication'])
    ring = PrintedXorRing(code.width,bounds['repeats'],bounds['coupling'])
    return ProtectedCutOrder(code,ring,retained),bounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--alpha',default='1/16')
    parser.add_argument('--degree',type=int,required=True)
    parser.add_argument('--row',type=int,action='append',default=[])
    args = parser.parse_args()
    source = json.load(sys.stdin)
    layout,c = growing_layout(source,F(args.alpha),args.degree)
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    print(json.dumps(dict(retained=layout.distance-1, informative_degree=layout.distance,
                          path_sites=layout.code.width, row_count=layout.ring.total,
                          repeats=c['repeats'], spacer=c['spacer'], demand_after=layout.demand_after,
                          true_log_odds_floor=16*len(source), truncated_log_odds_floor=14*len(source),
                          rows=[(j,layout.row(j)) for j in args.row])))


if __name__ == '__main__':
    main()
