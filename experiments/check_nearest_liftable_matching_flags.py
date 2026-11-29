"""Exact finite checks of distance from a matching to realizable row-error masks."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


def weight(mask):
    return bin(mask).count("1")


def scope_data(n, rows):
    columns = [0] * (3 * n)
    for i, (a, b, c) in enumerate(rows):
        for site in (a, n + b, 2 * n + c):
            columns[site] |= 1 << i
    syndromes = [0]
    for column in columns:
        syndromes += [mask ^ column for mask in syndromes]
    kernel = [x for x, mask in enumerate(syndromes) if mask == 0]
    assert len(kernel) == 4
    distances = {}
    for x, mask in enumerate(syndromes):
        if mask and mask not in distances:
            distances[mask] = min(weight(x ^ g) for g in kernel)
    return distances


def complete_control():
    n = 4
    rows = list(product(range(n), repeat=3))
    index = {row: i for i, row in enumerate(rows)}
    plant = sum(1 << index[i, i, i] for i in range(n))
    shifts = scope_data(n, rows)
    soundness = min(Fraction(weight(mask), d) for mask, d in shifts.items())
    assert soundness > 4
    denom, numer = soundness.denominator, soundness.numerator
    comparisons = 0
    nearest_margin = len(rows)
    for size in range(n + 1):
        for aa in combinations(range(n), size):
            for bb in permutations(range(n), size):
                for cc in permutations(range(n), size):
                    trial = sum(1 << index[row] for row in zip(aa, bb, cc))
                    mismatch = trial ^ plant
                    distance = weight(mismatch)
                    for shift, raw_distance in shifts.items():
                        gain = weight(mismatch ^ shift) - distance
                        assert gain * denom >= (numer - 4 * denom) * raw_distance
                        nearest_margin = min(nearest_margin, gain)
                    comparisons += len(shifts)
    assert comparisons == sum(comb(n, j) ** 3 * factorial(j) ** 2
                              for j in range(n + 1)) * len(shifts)
    return soundness, comparisons, nearest_margin


def latin_countercontrol():
    n = 5
    rows = [(i, j, (i + j) % n) for i in range(n) for j in range(n)]
    plant = sum(1 << (i * n + i) for i in range(n))
    shifts = scope_data(n, rows)
    residuals = {plant ^ mask for mask in [0, *shifts]}
    min_weight = min(weight(r) for r in residuals)
    # A genuine proposed matching, entirely off the planted diagonal.
    trial = (1 << 2) | (1 << 5)  # (0,2,2) and (1,0,1)
    selected = [rows[i] for i in range(len(rows)) if trial >> i & 1]
    assert all(len(set(part)) == len(selected) for part in zip(*selected))
    best = min(weight(r ^ trial) for r in residuals)
    closest = min(r for r in residuals if weight(r ^ trial) == best)
    assert (min_weight, weight(plant ^ trial), best) == (4, 7, 2)
    assert weight(closest) == 4
    return len(residuals), min_weight, weight(plant ^ trial), best


if __name__ == "__main__":
    print("Complete tripartite (expansion, nonplant comparisons, minimum margin):",
          *complete_control())
    print("Latin (coset size, minimum weight, distance to plant, distance to coset):",
          *latin_countercontrol())
