"""Compile raw SAT to near-uniform physical witness weights on common named scopes."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import comb
import sys

from common_physical_table_on_a_universal_clause_graph import (
    canonical_scopes, enabled_raw_corners, fixed_clause_layout, physical_layout_for_cut, universal_program,
)
from depth_of_a_hidden_physical_sat_bit import color_tail, sharp_site_strengths
from sat_bit_beyond_a_fixed_spacer_order import strengths_for_site_budget
from sat_bit_from_ordered_neutral_cycles import GuardedCut


def recurrence(triple):
    word = list(triple)
    for j in range(6):
        word.append(word[j] ^ word[j+1])
    return tuple(word)


def forbidden_clause(scope, corner):
    return tuple(-v if b else v for v, b in zip(scope, corner))


def balanced_source(n, formula):
    """One nine-bit register per unsigned raw triple, regardless of its enabled signs."""
    padded, enabled = enabled_raw_corners(n, formula)
    pad = padded+1
    rows = []
    for block, triple in enumerate(combinations(range(1, padded+1), 3)):
        w = tuple(range(pad+1+9*block, pad+10+9*block))
        for old, copy in zip(triple, w):
            for a, free in product((0, 1), repeat=2):
                rows.append(forbidden_clause((old, pad, copy), (a, free, 1-a)))
        for j in range(6):
            for a, b in product((0, 1), repeat=2):
                rows.append(forbidden_clause((w[j], w[j+1], w[j+3]), (a, b, 1 ^ a ^ b)))
        for corner in product((0, 1), repeat=3):
            if forbidden_clause(triple, corner) in enabled:
                f = recurrence(corner)
                rows.extend(forbidden_clause(w[j:j+3], f[j:j+3]) for j in range(7))
    return pad + 9*comb(padded, 3), rows


def extend_word(padded, raw, pad_bit=0):
    """Fill the unique recurrence registers of an assignment to the public inputs and pad."""
    if not 0 <= raw < 1 << padded or pad_bit not in (0, 1):
        raise ValueError("supply the padded raw word and one binary equality pad")
    value = raw | (pad_bit << padded)
    for block, triple in enumerate(combinations(range(padded), 3)):
        word = recurrence(tuple((raw >> v) & 1 for v in triple))
        start = padded + 1 + 9*block
        value |= sum(a << (start+j) for j, a in enumerate(word))
    return value


def reference_switch(n, formula, j):
    """A switch-one witness represents F; switch zero has exactly 2**j witnesses."""
    if not 0 <= j <= n:
        raise ValueError("the reference dimension must lie between zero and n")
    switch, last = n+1, n+1
    rows = []
    for row in formula:
        if len(row) > 3 or any(type(v) is not int or v == 0 or abs(v) > n for v in row):
            raise ValueError("expected raw clauses of length at most three on the declared names")
        if len(row) < 3:
            rows.append((-switch, *row))
        else:
            a, b, c = row
            last += 1
            rows.extend(((-a, last), (-b, last), (a, b, -last), (-switch, last, c)))
    rows.extend((switch, -v) for v in range(j+1, n+1))
    return last, rows, switch


def count_from_reference_bits(n, estimate):
    """Use calibrated bit estimates, with the accuracy hypotheses in the proof.

    estimate(j) returns a rational estimate of the ordinary reference switch bit.
    A failed search reports that the supplied estimates are outside the guarantee.
    """
    first = Q(estimate(0))
    if first < Q(1, 4):
        return Q(0)
    for j in range(n+1):
        probability = first if j == 0 else Q(estimate(j))
        if Q(3, 8) <= probability <= Q(3, 4):
            return (1 << j) * probability / (1-probability)
    raise ValueError("no reference estimate is inside the calibrated window")


def precise_strengths(m, retained, tolerance):
    epsilon = Q(tolerance)
    if not 0 < epsilon <= Q(1, 4):
        raise ValueError("expected positive tolerance at most one quarter")
    # The sufficient cap correction and bad-word bound both decay faster than 2**(-m).
    if m < precision_padding(epsilon):
        raise ValueError("more public padding is needed for the requested precision")
    base = sharp_site_strengths(retained, Q(1, m), 100)
    j = base['coupling']
    while True:
        a, rep = base['repeats'], base['replication']
        theta = Q(3, 1024**(j+1)-1)
        per_clause = 145*(6+8*j)*a*100*rep
        tail = color_tail(per_clause, theta, retained+1)
        if 100*m*rep*base['error'] <= epsilon/32 and tail <= 1:
            return {**base, 'theta': theta, 'rows_per_clause': per_clause,
                    'tail_per_clause': tail, 'tolerance': epsilon}
        j += 5
        base = strengths_for_site_budget(retained, Q(1, m), 100, j)


def precision_padding(epsilon):
    epsilon = Q(epsilon)
    if not 0 < epsilon <= Q(1, 4):
        raise ValueError("expected positive tolerance at most one quarter")
    # This integer is at least log2(64/epsilon).
    return 7 + epsilon.denominator.bit_length() - epsilon.numerator.bit_length()


def balanced_physical_layout(n, formula, retained, *, tolerance=None):
    count, rows = balanced_source(n, formula)
    if tolerance is not None:
        count = max(count, precision_padding(tolerance))
    program = universal_program(count, rows)
    m = len(program)
    if tolerance is None:
        return fixed_clause_layout(program, Q(1, m), retained)
    bounds = precise_strengths(m, retained, tolerance)
    scopes = canonical_scopes(program)
    occurrence = Counter(abs(v) for row in scopes for v in row)
    cut = GuardedCut(scopes, Q(1, m), max(occurrence.values()))
    return physical_layout_for_cut(cut, retained, bounds, bounds['replication']), bounds


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vars", type=int, required=True)
    parser.add_argument("--retain", type=int, default=1)
    parser.add_argument("--tolerance", type=Q)
    parser.add_argument("--row", type=int, action="append")
    args = parser.parse_args()
    formula = json.load(sys.stdin)
    if args.row is None:
        n, rows = balanced_source(args.vars, formula)
        print(json.dumps({"variables": n, "clauses": rows}))
    else:
        layout, bounds = balanced_physical_layout(args.vars, formula, args.retain, tolerance=args.tolerance)
        print(json.dumps({"program_clauses":layout.code.cut.m, "strength":bounds['coupling'],
                          "native_row_count_bits":layout.ring.total.bit_length(),
                          "rows":[(i,layout.row(i)) for i in args.row]}))
