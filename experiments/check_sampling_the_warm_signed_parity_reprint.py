"""Audit the parity heat bath, its backward replay, and the literal received word."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_recovering_signed_five_row_paths import literal_loss, scramble
from check_sat_loss_at_five_row_junctions import clause_weight
from correlated_bond_information import log_bounds
from native_reprint_of_robust_matching_losses import raw_parity_rows
from parity_scores_at_five_row_junctions import thermal_table
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from sampling_the_warm_signed_parity_reprint import (
    ParityHeatBath, UpdateThresholds, WarmParityReprint, oscillation, parity_surpluses)
from signed_pair_summaries_on_affine_sat import clauses_for


def clauses(rows, repetitions=1):
    return [row for scope, charge in rows for _ in range(repetitions)
            for row in clauses_for((scope,), charge)]


def loss(rows, word):
    return sum(w*((sum(word[i] for i in scope) % 2) ^ b) for scope, b, w in rows)


def signed_sections():
    scopes = ((1, 7, 3), (7, 3, 8), (3, 8, 1), (8, 1, 7))
    rows = list(zip(scopes, (1, 0, 1, 1))) + [(scopes[0], 0), (scopes[2], 1)]
    checked = 0
    for dec, t, copies in product((False, True), (F(1, 2), F(7, 8), F(1)), (1, 3)):
        source = clauses(rows, copies)
        law = WarmParityReprint(source, dec, t)
        names, reduced, scale = parity_surpluses(source)
        assert scale == copies and len(reduced) == 3
        baseline = None
        for bits in product((0, 1), repeat=len(names)):
            x = dict(zip(names, bits))
            literal = prod(clause_weight(tuple(x[abs(v)] ^ (v < 0) for v in c), t, dec) for c in source)
            score = law.raw.q**loss(reduced, x)
            if baseline is None:
                baseline = literal/score
            assert literal == baseline*score
            checked += 1
        opposite = WarmParityReprint(clauses([(scopes[0], 1), (scopes[0], 0)], 5), dec, F(1, 2**256))
        assert opposite.raw.uniform and len(opposite.sample_exact(Random(3))) == 4+40*(10+3*dec)
    try:
        parity_surpluses(clauses(rows)[1:])
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a broken native parity orbit")
    return checked


def even_degree_boxes():
    # Original variables are the six edges of K4; its four vertex stars are our parity rows.
    q = F(7, 12)
    rows = [((0, 1, 2), 1, 1), ((0, 3, 4), 0, 1), ((1, 3, 5), 1, 1), ((2, 4, 5), 1, 1)]
    law = ParityHeatBath(range(6), rows, q)
    assert law.gain == 4*oscillation(q, 2) < 1 < 4*oscillation(q, 1)
    transitions = refinements = 0
    for box in product((-1, 0, 1), repeat=6):
        words = list(product(*[(0, 1) if x < 0 else (x,) for x in box]))
        weighted_new = F(0)
        for i in range(6):
            probs = (F(0), *law.tables[i].probabilities, F(1))
            for threshold, (a, b) in enumerate(zip(probs, probs[1:])):
                target = list(box)
                law.apply(target, i, threshold)
                weighted_new += (b-a)*target.count(-1)/6
                for word in words:
                    full = list(word)
                    law.apply(full, i, threshold)
                    assert all(bound == -1 or bound == value for value, bound in zip(full, target))
                    refinements += 1
                transitions += 1
        assert weighted_new <= box.count(-1)*(1-(1-law.gain)/6)
    return transitions, refinements


def finite_backward_law():
    # One block of three maps; enumerate the fixed point of rejection plus chronological replay.
    q = F(3, 4)
    rows = [((0, 1, 2), 1, 1)]
    law = ParityHeatBath(range(3), rows, q)
    words = tuple(product((0, 1), repeat=3))
    weights = {w: q**loss(rows, w) for w in words}
    total = sum(weights.values())
    pi = {w: mass/total for w, mass in weights.items()}
    marks = []
    probs = (F(0), *law.tables[0].probabilities, F(1))
    for i, j in product(range(3), range(3)):
        marks.append((i, j, (probs[j+1]-probs[j])/3))
    observed = Counter()
    success = F(0)
    for block in product(marks, repeat=3):
        weight = prod(p for _, _, p in block)
        box = [-1]*3
        for i, j, _ in block:
            law.apply(box, i, j)
        if -1 not in box:
            success += weight
            observed[tuple(box)] += weight
        else:
            for x in words:
                y = list(x)
                for i, j, _ in block:
                    law.apply(y, i, j)
                observed[tuple(y)] += pi[x]*weight
    assert dict(observed) == pi and 0 < success < 1

    class Marks:
        def __init__(self, data):
            self.data = iter(data)

        def randrange(self, size):
            answer = next(self.data)
            assert 0 <= answer < size
            return answer

    grid = law.tables[0].grid
    law.block_length = 3
    marks = Marks((0, grid-1, 0, 0, 0, grid-1, 0, 0, 1, 0, 2, 0))
    assert law.draw(marks) == {0: 0, 1: 1, 2: 1} and next(marks.data, None) is None
    # Exercise the low-probability dyadic refinement on the two sides of one exact boundary.
    table = UpdateThresholds(F(1, 2), 1)
    boundary = table.buckets[0]
    assert table.draw(Marks((boundary, 0, 0))) == 0
    assert table.draw(Marks((boundary, 1, 1))) == 1
    return len(words), 9**3, success


def robust_geometry(old, sample):
    rows = list(raw_parity_rows(RobustMatchingLift(old, 13)))
    source = clauses(rows)
    names, reduced, scale = parity_surpluses(source)
    assert scale == 1
    degree = Counter(i for scope, _, _ in reduced for i in scope)
    assert set(degree.values()) <= {8, 10, 24, 32, 48}
    price = {i: 31 if d == 48 else 20 if d == 32 else 16 for i, d in degree.items()}
    columns = Counter()
    for scope, _, w in reduced:
        for i in scope:
            columns[i] += w*(sum(price[j] for j in scope)-price[i])
    bound = max(F(value, price[i]) for i, value in columns.items())
    assert bound <= F(1972, 31) < 64
    k = 0
    for q in (F(97, 100), F(98, 100), F(99, 100)):
        law = ParityHeatBath(names, reduced, q)
        assert law.gain <= bound*oscillation(q, 48) < 1
        k += len(degree)
    scores = []
    if sample:
        for dec in (False, True):
            rng = Random(483+dec)
            printed, rename = scramble(source, dec, rng)
            native = WarmParityReprint.from_received(printed, F(7, 8))
            actual = native.sample_exact(rng)
            assert len(actual) == len(names)+1+(10+3*dec)*len(source)
            raw = {i: actual[abs(rename(i))] ^ (rename(i) < 0) for i in names}
            original_loss = loss(reduced, raw)
            physical_loss = literal_loss(printed, actual)
            assert 0 < original_loss < len(rows) and 0 < physical_loss < len(printed)
            scores.append((len(printed), len(actual), original_loss, physical_loss))
    return len(rows), len(names), bound, k, scores


def usable_repetitions():
    lo, hi = log_bounds(F(33, 31))
    observed = []
    for dec in (False, True):
        h0, h1, h2, h3 = thermal_table(dec, F(7, 8))
        a, b = log_bounds(h1**3*h3/(h0*h2**3))
        least_upper = int(lo/(2*b))
        assert least_upper == int(hi/(2*a)) == (1661 if dec else 1676)
        observed.append(least_upper)
    assert F(31, 33)**24 > F(1, 5)
    return observed


if __name__ == "__main__":
    print("Literal source weights after cancellation and repetition", signed_sections(), flush=True)
    print("Interval transitions and enclosing completed updates", even_degree_boxes(), flush=True)
    print("Backward fixed point and rare dyadic marks", finite_backward_law(), flush=True)
    print("Certified repetition budgets at 7/8", usable_repetitions(), flush=True)
    for old, full in [([(1, 2, 3)], False), ([(1, 2, 3), (-2, -3, -4)], False),
                      ([(-1, -2, -3)], True)]:
        print("Robust incidence tests and full received draws", robust_geometry(old, full), flush=True)
