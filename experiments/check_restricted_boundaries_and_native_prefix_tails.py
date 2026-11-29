"""Exact local saturation, residual boundary, and separated prefix stopping probabilities."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_separated_coefficients_on_native_gap_sources import balls, boundary_checks, incidence
from composed_degree_of_shared_boolean_gates import raw_names, row_failure, value
from hard_restrictions_on_native_conjunction_chains import (
    local_kill_probability, local_options, packed_word, restrict_poly, signal_support,
    signed_value, source_residual, source_signals,
)


def local_signs():
    stats = Counter()
    for order, signs, mode, root in product(permutations((1, 2, 3)), product((-1, 1), repeat=3),
                                            ("bare", "decorated"), (0, 1)):
        row = tuple(i*s for i, s in zip(order, signs))
        signals, centers = source_signals([row], mode, root, 2)
        _, _, (block,) = print_native([row], mode == "decorated")
        for word in range(8):
            expected = value(row_failure(raw_names(3), row, 2), word, 2)
            assert sum(value(row_failure(signals, r, 2), word, 2) for r in block) == expected
            stats["actual one-block printed row evaluations"] += len(block)
        for j, center in enumerate(centers):
            if center is None:
                continue
            for sign in (-1, 1):
                poly = signed_value(signals, sign*(j+1), 2)
                kill, total = local_kill_probability([row], 3, center, poly)
                assert kill and total-kill and 7*kill >= total
                stats["signed nonconstant native signals"] += 1
                stats["exact one-in-seven cases"] += int(total == 7 and kill == 1)
        false = {abs(l)-1: int(l < 0) for l in row}
        assert value(row_failure(raw_names(3), row, 2), packed_word(false), 2) == 1
        pass_flag = [1-value(row_failure(raw_names(3), row, 2), packed_word(x), 2)
                     for x in local_options([row], 3, 3)]
        assert pass_flag == [1]*7
        stats["unblockable clause-pass and all-false controls"] += 1
    return stats


def cycle_rows(size):
    return [(i+1, -(size+i+1), (i+1) % size+1) for i in range(size)]


def separated_residuals():
    stats = Counter()
    rng = Random(4187)
    for size in (7, 11, 25):
        rows = cycle_rows(size)
        q, adj = incidence(rows)
        excluded = balls(adj, 8)
        packs = [(j,) for j in range(len(adj))]
        allowed = [(i, j) for i, j in combinations(range(len(adj)), 2) if j not in excluded[i]]
        packs += rng.sample(allowed, min(24, len(allowed)))
        for pack in packs:
            for choices in product(*(local_options(rows, q, c) for c in pack)):
                pins = {j: b for assignment in choices for j, b in assignment.items()}
                assert len(pins) == sum(map(len, choices))
                residual = source_residual(rows, pins)
                keys = set(residual)
                for i, row in enumerate(rows):
                    actual = restrict_poly(row_failure(raw_names(q), row, 2), pins, 2)
                    expected = row_failure(raw_names(q), residual[i], 2) if i in keys else {}
                    assert actual == expected
                    stats["specialized source clauses"] += 1
                stats["residual subfamily boundaries"] += boundary_checks(
                    rows, residual, rng, size == 7)
                stats["separated cluster assignments"] += 1
    return stats


def survival_probability(order, neighborhoods, p, kill):
    result = Fraction(1)
    for n in range(1, len(order)+1):
        for chosen in combinations(order, n):
            if any(i in neighborhoods[j] for i, j in combinations(chosen, 2)):
                continue
            union = set().union(*(neighborhoods[i] for i in chosen))
            multiplicity = prod(kill[i] for i in chosen)
            result += (-1)**n*p**n*(1-p)**(len(union)-n)*multiplicity
    return result


def exact_stopping_laws():
    stats = Counter()
    rows = cycle_rows(35)
    q, adj = incidence(rows)
    neighborhoods = balls(adj, 8)
    far = balls(adj, 16)
    cap = max(map(len, neighborhoods))
    p = Fraction(1, 2*cap)
    signals, centers = source_signals(rows, "decorated", 1, 2)
    exemplars = {c: f for c, f in zip(centers, signals) if c is not None}
    rng = Random(8103)
    for _ in range(28):
        base_order = rng.sample(list(exemplars), 8)
        # Repetition may be heavy; use the first occurrence of each center.
        repeated = [j for i in base_order for j in [i]*(1+rng.randrange(12))]
        order = list(dict.fromkeys(repeated))
        kill = {i: Fraction(*local_kill_probability(rows, q, i, exemplars[i])) for i in order}
        expectation = Fraction(0)
        previous = Fraction(1)
        independent = []
        for end, center in enumerate(order, 1):
            if all(center not in far[i] for i in independent):
                independent.append(center)
            survival = survival_probability(order[:end], neighborhoods, p, kill)
            exact_independent = prod(1-kill[i]*p*(1-p)**(len(neighborhoods[i])-1)
                                     for i in independent)
            assert 0 <= survival <= previous and survival <= exact_independent
            assert exact_independent <= (1-Fraction(1, 28*cap))**len(independent)
            assert end <= len(independent)*max(map(len, far))
            previous = survival
            expectation += survival
            stats["exact stopping tails"] += 1
        assert expectation <= len(order)
        stats["repeated physical-center visits"] += len(repeated)
    return stats


if __name__ == "__main__":
    print("Both native values on satisfying local clusters", local_signs())
    print("Hard residuals after selected raw and clause pins", separated_residuals())
    print("Exact inclusion-exclusion for isolated marks and signed stops", exact_stopping_laws())
