"""Certify the full physical row mean on planar grouped original interactions."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from minimizing_planar_fano_bands import Factor, band_minimum
from positive_wire_contraction_for_the_robust_row_mean import recover_source, row_estimate


def grouped_tables(clauses):
    corners = defaultdict(Counter)
    for row in clauses:
        scope = tuple(sorted(map(abs, row)))
        if len(scope) != 3 or len(set(scope)) != 3 or not scope[0]:
            raise ValueError("expected a proper original ternary")
        signs = {abs(v): int(v < 0) for v in row}
        corners[scope][tuple(signs[v] for v in scope)] += 1
    tables, base = {}, 0
    for arity in (3, 2, 1):
        for scope in [s for s in corners if len(s) == arity]:
            counts = corners.pop(scope)
            bits = list(product((0, 1), repeat=arity))
            floor = min(counts[b] for b in bits)
            base += floor
            costs = {b: counts[b]-floor for b in bits}
            active = [j for j in range(arity) if any(
                costs[b] != costs[b[:j]+(1-b[j],)+b[j+1:]] for b in bits)]
            if not active:
                continue
            if len(active) == arity:
                tables[-1-len(tables)] = Factor(scope, costs)
                continue
            smaller = tuple(scope[j] for j in active)
            reduced = {tuple(b[j] for j in active): value for b, value in costs.items()}
            corners[smaller].update(reduced)
    return tables, base


def planar_estimate(clauses, gates, rows):
    """Return a certified interval, a scored old word and the retained band bounds."""
    tables, base = grouped_tables(clauses)
    m = len(clauses)
    names = {abs(v) for row in clauses for v in row}
    lower = base
    upper = m
    best_word = dict.fromkeys(names, 0)
    history = []
    for power in range(18):
        period = 1 << power
        bits, report = band_minimum(tables, period)
        word = {v: bits.get(v, 0) for v in names}
        actual = sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in clauses)
        if actual != base+report["scored_loss"]:
            raise ArithmeticError("old word does not attain the grouped table sum")
        lower = max(lower, base+report["retained_lower_bound"])
        if actual <= upper:
            upper, best_word = actual, word
        if lower > upper:
            raise ArithmeticError("inconsistent optimum bounds")
        lo = Fraction(4*gates+2*lower, rows)
        mean, correction = row_estimate(m, gates, rows, upper)
        hi = mean+correction
        history.append((period, lower, upper, report["omitted_range"], report["peak_variables"]))
        if (hi-lo)/2 < Fraction(1, 1 << 22):
            return (lo+hi)/2, (hi-lo)/2, best_word, history
    raise ArithmeticError("the universal band precision bound failed")


def planar_numbered(parities):
    clauses, gates, rows = recover_source(parities)
    estimate, radius, word, history = planar_estimate(clauses, gates, rows)
    return estimate, radius, clauses, word, history
