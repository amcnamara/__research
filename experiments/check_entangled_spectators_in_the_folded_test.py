"""Exact signed-address and bipartite measurement checks for the folded pair test."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random

from check_quantum_memory_in_the_folded_pivot_test import (
    add_matrices, bounded_above, difference, identity, inner_kernel, plus, square,
    times, transform, zero,
)
from check_visible_questions_in_the_folded_pivot_test import all_subsets, folded_column


X = (0, 1, 0)
Z = (0, 0, 1)
SIGNS = (-1, 1)


@cache
def jordan(left, right):
    a, x, z = left
    b, y, w = right
    return a*b + x*y + z*w, a*y + b*x, a*w + b*z


@cache
def joint_effect(left, right, s, t):
    p = times(F(1, 2), plus(identity, times(s, left)))
    q = times(F(1, 2), plus(identity, times(t, right)))
    # P Q P = 2(P ∘ (P ∘ Q)) - P² ∘ Q, with P a projector.
    out = difference(times(2, jordan(p, jordan(p, q))), jordan(p, q))
    assert bounded_above(zero, out)
    return out


def remote(effect, coherent):
    """Unnormalized spectator block for (3|00>+4|11>)/5, or its dephasing."""
    a, x, z = effect
    upper, lower = F(9, 25)*(a+z), F(16, 25)*(a-z)
    return (upper+lower)/2, F(12, 25)*x if coherent else 0, (upper-lower)/2


def column_on(labels, raw):
    tags, addresses = folded_column({m: m + 1 for m in range(256)}, labels)
    return [times(1 if tag > 0 else -1, raw[abs(tag) - 1]) for tag in tags], addresses


def spectral_checks(counts):
    rng = Random(114485)
    axes = [identity, X, Z, (0, F(3, 5), F(4, 5))]
    raw = [times(rng.choice(SIGNS), rng.choice(axes)) for _ in range(256)]
    occurrences = Counter()
    for missing in range(5):
        labels = tuple(y for y in range(8) if y != missing)
        column, addresses = column_on(labels, raw)
        occurrences.update(addresses)
        weights = [square(w) for w in transform(column)]
        assert add_matrices(weights) == identity
        assert all(bounded_above(zero, w) for w in weights)
        assert all(w == zero for beta, w in enumerate(weights) if beta.bit_count() % 2 == 0)
        counts["positive Fourier effects on signed domains"] += len(weights)
        shifts = []
        for shift in range(128):
            types = Counter((first, column[g ^ shift]) for g, first in enumerate(column))
            literal = times(F(1, 128), add_matrices(times(n, jordan(a, b))
                                                    for (a, b), n in types.items()))
            spectral = add_matrices(times((-1)**((beta & shift).bit_count()), w)
                                    for beta, w in enumerate(weights))
            assert literal == spectral
            shifts.append(literal)
            for s, t in product(SIGNS, repeat=2):
                effect = times(F(1, 128), add_matrices(times(n, joint_effect(a, b, s, t))
                                                       for (a, b), n in types.items()))
                assert effect == times(F(1, 4), plus(identity, times(s*t, spectral)))
                for coherent in (False, True):
                    assert bounded_above(zero, remote(effect, coherent))
                    counts["literal signed pair and spectator blocks"] += 1
        for selected, f, noise in product(range(3), range(4), (F(1, 8), F(1, 32))):
            projection = tuple((y >> selected) & 1 for y in labels)
            forced = sum(1 << i for i, x in enumerate(projection) if f >> x & 1)
            optional = 127 ^ forced
            expected = add_matrices(times(noise**s.bit_count() * (1-noise)**(optional^s).bit_count(),
                                          shifts[forced | s]) for s in all_subsets(optional))
            for coherent in (False, True):
                terms = []
                for beta, w in enumerate(weights):
                    fibers = [sum((beta >> i) & 1 for i, z in enumerate(projection) if z == x)
                              for x in range(2)]
                    terms.append(times(inner_kernel(f, fibers, noise), remote(w, coherent)))
                assert add_matrices(terms) == remote(expected, coherent)
                counts["steered conditional correlations"] += 1
    assert max(occurrences.values()) == 5


def two_scope_device(counts):
    # Each scope forbids 0,1,2,3,4 in five separate clauses. Labels 5 and 6 survive all.
    for axis in (X, Z):
        raw = []
        for mask in range(256):
            high, low = (1-2*((mask >> y) & 1) for y in (5, 6))
            raw.append(plus(times(F(high+low, 2), identity), times(F(high-low, 2), axis)))
        for missing in range(5):
            labels = tuple(y for y in range(8) if y != missing)
            column, _ = column_on(labels, raw)
            weights = [square(w) for w in transform(column)]
            singleton = {labels[i]: weights[1 << i] for i in range(7)}
            assert singleton[5] == times(F(1, 2), plus(identity, axis))
            assert singleton[6] == times(F(1, 2), difference(identity, axis))
            assert add_matrices(w for i, w in enumerate(weights) if i.bit_count() != 1) == zero
            for noise, f in product((F(1, 8), F(1, 32), F(1, 1031)), (1, 2)):
                # Bit zero of the label is the selected source variable.
                response = add_matrices(times(inner_kernel(f, [int(y % 2 == 0), int(y % 2 == 1)], noise),
                                              singleton[y]) for y in (5, 6))
                orientation = 1 if f == 1 else -1
                assert response == plus(times(-noise, identity), times(orientation*(1-noise), axis))
                assert (1-noise)**2 > F(1, 2)  # (1-e)/sqrt(2) exceeds 1/2.
                counts["finite Bell-device settings"] += 1
                assert joint_effect(axis, axis, 1, -1) == zero
            if axis == Z:
                # The diagonal separable state steers into orthogonal spectator sectors.
                a, b = (remote(singleton[y], False) for y in (5, 6))
                assert a[0] > 0 and b[0] > 0 and jordan(a, b) == zero
                assert plus(a, b) == remote(identity, False)
                counts["separable states with visible spectral labels"] += 1
    # Lower enclosures for the unconditioned (probability 1/6) gap throughout e<=1/8.
    assert F(71, 100)**2 > F(1, 2)
    assert F(7, 8)*(1-F(71, 100))/6 > F(1, 25)


def main():
    counts = Counter()
    spectral_checks(counts)
    two_scope_device(counts)
    for category, count in counts.items():
        print(f"{count:,} {category}")


if __name__ == "__main__":
    main()
