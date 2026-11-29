"""Check the warm repetition budget, received decision margin and bounded-degree converse."""

from collections import Counter
from fractions import Fraction as F
from itertools import chain, product
from math import ceil, factorial, isqrt

from check_large_signed_classes_on_ordinary_gap_and_row_inputs import native_counts
from check_random_row_on_the_robust_parity_reprint import old_formula
from check_sat_loss_at_five_row_junctions import print_native
from correlated_bond_information import log_bounds
from marked_temperature_response_of_native_parity_rows import (
    COLD, cold_repetitions, mean_from_parity, parity_polynomials, repeated_native_rows, signed_gap_threshold)
from native_reprint_of_robust_matching_losses import raw_parity_rows
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_pair_summaries_on_affine_sat import clauses_for


def counts_and_margin():
    for m in range(1, 10001):
        assert (1+isqrt(12*m-1))**2 <= 16*m
    margin = (F(3, 32)-F(2, 497))/(100*29936)-F(1, 76*(1 << 125))
    assert F(199, 200)*margin > F(1, 1 << 25)
    reports = []
    for old in ([(1, 2, 3)], old_formula(True), old_formula(False)):
        m = len(old)
        g, s = native_counts(old)
        lift = RobustMatchingLift(old, 13)
        counts = Counter(site for sites, _ in raw_parity_rows(lift) for site in sites)
        assert sum(counts.values()) == 3*s and max(counts.values()) <= 48
        assert s <= 29936*m and (m != 1 or s == 29936)
        for dec, t in product((False, True), (COLD, F(7, 8), F(31, 32))):
            _, _, _, delta = parity_polynomials(dec).evaluate(t)
            threshold = signed_gap_threshold(dec, t, m, g, s)
            yes = mean_from_parity(dec, t, (4*g+F(2*m, 497))/s+F(1, 1 << 125))
            no = mean_from_parity(dec, t, (4*g+F(3*m, 16))/s)
            error = F(1, 1 << 25) if t == COLD else delta/(1 << 25)
            assert yes+error < threshold < no-error
        reports.append((m, g, s, max(counts.values())))
    return reports, float(margin)


def certify_repetitions(decorated):
    data = parity_polynomials(decorated)
    ac, bc, _, _ = data.evaluate(COLD)
    target = log_bounds(ac/bc)
    # This rational Taylor lower bound proves 253*log(2)<176.
    assert sum(F(176, 253)**j/factorial(j) for j in range(6)) > 2
    reports = []
    for t in (COLD/2, COLD, F(1, 1 << 130), F(1, 16), F(1, 2), F(7, 8), F(15, 16)):
        a, b, _, _ = data.evaluate(t)
        k = cold_repetitions(decorated, t)
        lo, hi = log_bounds(a/b)
        if t <= COLD:
            assert k == 1 and b*ac <= bc*a
            least = 1
        else:
            assert k*lo >= target[1]
            least = ceil(target[0]/hi)
            assert least == ceil(target[1]/lo) <= k
        if t >= F(1, 2):
            assert F((1-t)**4, 16) <= lo <= hi <= (1-t)**4/(4*t)
            assert (1-t)**4*k < 4100
        reports.append((str(t) if t >= F(1, 16) else "cold", least, k))
    return reports


def emitted_rows(decorated):
    parities = [((1, 2, 3), 1), ((1, 5, 3), 0), ((2, 3, 5), 1)]
    copies = cold_repetitions(decorated, F(1, 1 << 132))
    assert copies == 2
    ordinary = [row for scope, rhs in parities for _ in range(copies) for row in clauses_for((scope,), rhs)]
    anchor, last, blocks = print_native(ordinary, decorated)
    emitted = list(repeated_native_rows(iter(parities), decorated, copies))
    assert emitted == list(chain.from_iterable(blocks))
    assert {abs(x) for row in emitted for x in row if abs(x) >= anchor} == set(range(anchor, last+1))
    return len(emitted)


def finite_energy():
    # Use the four faces of a tetrahedron, with a conflicting repeated face.
    rows = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 0), ((1, 2, 3), 1), ((0, 1, 2), 0)]
    def discrepancy(word, scope, rhs):
        return (sum(word[j] for j in scope) & 1) ^ rhs
    degree = Counter(i for scope, _ in rows for i in scope)
    checked = 0
    for dec, t, copies in product((False, True), (F(1, 4), F(1, 2), F(7, 8), F(1)), (1, 2, 5)):
        good, bad, _, _ = parity_polynomials(dec).evaluate(t)
        q = (bad/good)**copies
        partition = marked = 0
        for w in product((0, 1), repeat=4):
            loss = sum(discrepancy(w, s, b) for s, b in rows)
            weight = q**loss
            partition += weight
            marked += loss*weight
            for scope, rhs in rows:
                pivot = min(scope, key=degree.get)
                v = tuple(x ^ int(i == pivot) for i, x in enumerate(w))
                other = q**sum(discrepancy(v, s, b) for s, b in rows)
                atom = (weight if discrepancy(w, scope, rhs) else other)/(weight+other)
                bound = q**degree[pivot]
                assert bound/(1+bound) <= atom <= 1/(1+bound)
                checked += 1
        center = F(marked, len(rows)*partition)
        bound = q**max(degree.values())
        assert 2*abs(center-F(1, 2)) <= (1-bound)/(1+bound)
    return checked


if __name__ == "__main__":
    print("Actual row counts and uniform calibrated margin:", counts_and_margin())
    for decorated in (False, True):
        print("Decorated, least and sufficient budgets, streamed rows:", decorated,
              certify_repetitions(decorated), emitted_rows(decorated))
    print("Conditional row flips at the actual repeated odds:", finite_energy())
