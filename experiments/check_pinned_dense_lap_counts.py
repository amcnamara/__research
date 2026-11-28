"""Exhaustive physical start flags, finite-energy rows and pinned partition intervals."""

from fractions import Fraction as F
from itertools import product

from check_walls_on_three_frustrated_triangle_laps import layout
from four_phase_native_triangle_laps import FourPhaseLaps
from four_phase_threshold_counts import phase_counts
from pinned_dense_lap_counts import _marks, pinned_partition_interval, pinned_seam_payoff


def pin_controls(law):
    cases = [
        ({0: 0}, {}),
        ({}, {0: 1, law.n: 0}),
        ({1: 1}, {2*law.n: 1, 1: 0}),
        ({0: 0, 1: 1}, {i: i % 2 for i in range(law.length)}),
    ]
    flips = [sum(x << (j*law.n) for j, x in enumerate(row)) for row in product(range(2), repeat=3)]
    payoffs = comparisons = coarse_counts = exact_counts = 0
    for records, private in cases:
        payoff = pinned_seam_payoff(law, records, private)
        _, names = _marks(law, records, private)
        for p in range(4):
            for v in names:
                for a in range(32):
                    labels = [8*p] * law.n
                    labels[v] = a
                    b, h = law.packed(labels)
                    # A local-payoff call always gets canonical open labels.
                    if (h ^ ~b) & law.starts:
                        continue
                    reference = F(0)
                    if all(labels[j] // 8 == value for j, value in records.items()):
                        for flip in flips:
                            actual = h ^ flip
                            if all((actual >> i) & 1 == bit for i, bit in private.items()):
                                reference += law.weight(b, actual, "printed")
                    assert 8 * payoff(labels) * law.weight(b, h, "open") == reference
                    payoffs += 1
        target = F(sum(phase_counts(law, "printed", records, private).values()),
                   law.integer_scale) * law.unit
        for epsilon in (F(1, 4), F(1, 1 << 256)):
            low, high = pinned_partition_interval(law, epsilon, records, private)
            assert 0 < low <= target <= high <= (1 + epsilon)*low
            exact_counts += low == high
            coarse_counts += low != high
            comparisons += 1
    assert exact_counts and coarse_counts
    return payoffs, comparisons, coarse_counts, exact_counts


def one_name_rows(law):
    checked = 0
    for phase, v in product(range(4), range(law.n)):
        labels = [8*phase] * law.n
        labels[(v+1) % law.n] = (8*phase+11) % 32
        weights = []
        for a in range(32):
            labels[v] = a
            b, h = law.packed(labels)
            weights.append(law.weight(b, h, "printed"))
        assert min(weights)/sum(weights) >= (law.t/2)**6 / 32
        checked += 1
    return checked


if __name__ == "__main__":
    fixture = FourPhaseLaps(layout(4, 73))
    print("Canonical evidence payoffs, pinned counts, strict enclosures and exact fallbacks", pin_controls(fixture))
    print("Complete pinned conditional rows", one_name_rows(fixture))
