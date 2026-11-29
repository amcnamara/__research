"""Exact randomized tests at nonconstant power on the reciprocal packet laws."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod

from succinct_signed_packets_for_circuit_acceptance import block_weights, factors


def grouped_products(ratios, copies):
    counts = Counter({Fraction(1): 1})
    for _ in range(copies):
        updated = Counter()
        for old, multiplicity in counts.items():
            for value in ratios:
                updated[old * value] += multiplicity
        counts = updated
    return counts


def cheapest_active_mass(counts, normalizer, alpha):
    """Take the lowest inactive likelihoods, fractionally at the last value."""
    size = sum(counts.values())
    remaining = alpha * size
    total = Fraction(0)
    for value, count in sorted(counts.items()):
        accepted = min(remaining, count)
        total += value * accepted
        remaining -= accepted
        if not remaining:
            return total / (size * normalizer)
    raise ValueError("active acceptance exceeds one")


def dual_bound(likelihoods, alpha):
    """Exact LP dual from ungrouped active atoms at each candidate threshold."""
    counts = Counter(likelihoods)
    return max(threshold * alpha
               - sum(((threshold - v) * count for v, count in counts.items() if v < threshold),
                     Fraction(0))
               / len(likelihoods)
               for threshold in counts)


def actual_packets():
    tests = 0
    for mode in ("raw", "bare", "decorated"):
        for activity in (Fraction(1, 2), Fraction(1, 1 << 256)):
            weights = block_weights(mode, activity)
            ratios = [weights[z ^ 1] / w for z, w in enumerate(weights)]
            _, mean = factors(weights)
            assert mean == sum(ratios) / 8 > 1
            minimum = min(ratios)
            minimum_mass = Fraction(ratios.count(minimum), 8)
            for d in (1, 2, 3):
                normalizer = mean ** d
                counts = grouped_products(ratios, d)
                likelihoods = [prod(symbols) / normalizer for symbols in product(ratios, repeat=d)]
                assert sum(likelihoods) == len(likelihoods)
                endpoint = minimum_mass ** d
                powers = {Fraction(1), Fraction(3, 8), Fraction(7, 9), Fraction(2, 3) ** d,
                          Fraction(1, 3) ** d, endpoint / 7, endpoint, (1 + endpoint) / 2}
                for alpha in powers:
                    beta = cheapest_active_mass(counts, normalizer, alpha)
                    assert beta == dual_bound(likelihoods, alpha)
                    assert (alpha / beta == (mean / minimum) ** d) == (alpha <= endpoint)
                    if alpha == 1:
                        assert beta == 1
                    tests += 1
    return tests


def binomial_test(d):
    """A fair binary symbol has r=1/3 or 3. Under I its high symbol has mass 9/10."""
    assert d % 4 == 0
    # a = D(Bernoulli(1/4) || Bernoulli(1/2)).
    alpha = Fraction(2**d, 3**(3*d//4))
    remaining = alpha * 2**d
    numerator = Fraction(0)
    for high in range(d + 1):
        accepted = min(remaining, comb(d, high))
        numerator += accepted * 9**high
        remaining -= accepted
        if not remaining:
            beta = numerator / 10**d
            return high, alpha / beta
    raise AssertionError("no selected binomial level")


def check_binomial_rates():
    # Lower-tail KL is strictly decreasing in the high-symbol frequency on
    # [0,1/2]. Its optimizer here has high frequency 1/4, so y_a=-log(3)/2.
    # Validate bounds on the normalized log ratio using integer powers only.
    mean = Fraction(5, 3)
    cases = [(16, 6, 33, 34), (64, 18, 44, 45), (256, 67, 48, 49),
             (1024, 259, 49, 50), (4096, 1028, 49, 50)]
    for d, level, lower, upper in cases:
        crossing, ratio = binomial_test(d)
        assert crossing == level
        scaled = (ratio / mean**d)**100
        assert 3**(lower*d) < scaled < 3**(upper*d)
    return [(d, level) for d, level, _, _ in cases]


if __name__ == "__main__":
    print("Exact primal/dual packet optima, including the minimum-atom endpoint:", actual_packets())
    print("Binomial powers at a positive KL cost, with exact cutoff levels:", check_binomial_rates())
