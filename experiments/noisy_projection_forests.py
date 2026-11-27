"""Exact conditional-kernel and shared-map checks on one ten-symbol incidence."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from balanced_projection_residual import LABELS


def tv(first, second):
    return sum(abs(a - b) for a, b in zip(first, second)) / 2


def maximal_update(source, target, old):
    """Conditional new output given the old output in a maximal coupling."""
    common = [min(p, q) for p, q in zip(source, target)]
    move = 1 - common[old] / source[old]
    if not move:
        return [(old, F(1))]
    residual = 1 - sum(common)
    answer = [(i, move * (q - c) / residual) for i, (q, c) in enumerate(zip(target, common)) if q > c]
    if move < 1:
        answer.append((old, 1 - move))
    return answer


def check_orientation(reference, changed, seeds):
    # Rows are unnormalized joint masses in parent/child order.
    parent_mass = [sum(row) for row in reference]
    baseline = [tuple(p / s for p in row) for row, s in zip(reference, parent_mass)]
    target = [tuple(x / sum(row) for x in row) if sum(row) else base
              for base, row in zip(baseline, changed)]
    edge_tv = tv(sum(reference, ()), sum(changed, ()))
    row_tvs = [tv(p, q) for p, q in zip(baseline, target)]
    assert sum(row_tvs) <= 2 * edge_tv / min(parent_mass)

    actual = [Counter() for _ in target]
    changed_map = total = F(0)
    for seed in seeds:
        rows = [maximal_update(p, q, old) for p, q, old in zip(baseline, target, seed)]
        for draws in product(*rows):
            new = tuple(y for y, _ in draws)
            mass = prod(w for _, w in draws) / len(seeds)
            changed_map += mass * (seed != new)
            total += mass
            for counts, y in zip(actual, new):
                counts[y] += mass
    assert total == 1 and changed_map <= sum(row_tvs)
    for i, row in enumerate(target):
        for j, prob in enumerate(row):
            assert F(sum(seed[i] == j for seed in seeds), len(seeds)) == baseline[i][j]
            assert actual[i][j] == prob
    return len(target), sum(sum(row) == 0 for row in changed)


def check_two_noisy_switches():
    # A retained path goes through port 0 of each clause. Compare their
    # votes on missing port 1 at a second shared variable.
    rates = (F(0), F(1, 3), F(1, 2), F(1))
    for left_rate, right_rate in product(rates, repeat=2):
        mass = disagreement = F(0)
        for z, left, right in product(range(2), LABELS, LABELS):
            left_prob = (1 - left_rate if left[0] == z else left_rate) / 5
            right_prob = (1 - right_rate if right[0] == z else right_rate) / 5
            atom = left_prob * right_prob / 2
            mass += atom
            if left[1] != right[1]:
                disagreement += atom
        assert mass == 1
        assert 1 - 2 * disagreement == (1 - 2 * left_rate) * (1 - 2 * right_rate) / 25
        assert disagreement >= F(12, 25)
    print("16 two-switch noise settings passed, including full reversal and fair noise")


def main():
    bits = tuple(word[0] for word in LABELS)
    canonical = tuple(tuple(F(b == old, 10) for b in range(2)) for old in bits)
    rho = F(1, 13)
    noisy = tuple(tuple((1 - rho if b == old else rho) / 10 for b in range(2)) for old in bits)
    # Label zero and bit one both become null parents in the appropriate orientations.
    biased = tuple((F(i != 0, 9), F(0)) for i in range(10))
    assert canonical[0][1] == 0 < noisy[0][1]
    assert tv(sum(canonical, ()), sum(noisy, ())) == rho

    # Five coupled pairs of labels for incoming bits 0 and 1. Exactly one
    # seed transmits a bit change to each outgoing port.
    clause_seeds = ((0, 5), (1, 7), (2, 6), (3, 8), (4, 9))
    for port in (1, 2):
        assert sum(LABELS[a][port] != LABELS[b][port] for a, b in clause_seeds) == 1
    rows = nulls = 0
    for changed in (noisy, biased):
        for first, second, seeds in ((canonical, changed, [bits]),
                                     (tuple(zip(*canonical)), tuple(zip(*changed)), clause_seeds)):
            count, unsupported = check_orientation(first, second, seeds)
            rows += count
            nulls += unsupported
    assert (rows, nulls) == (24, 2)
    print("4 joint map couplings, 24 conditional rows, 2 null parents and a new support atom passed")
    check_two_noisy_switches()


if __name__ == "__main__":
    main()
