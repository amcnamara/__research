"""Exact enumeration of weighted pair measurements and the Bernstein parameters."""

from fractions import Fraction
from itertools import combinations, product


def qubit(x, z):
    assert x*x + z*z == 1
    return ((z, x), (x, -z))


def outcome_projector(observable, sign):
    return tuple(tuple(Fraction((i == j) + sign*entry, 2)
                       for j, entry in enumerate(row))
                 for i, row in enumerate(observable))


def trace_product(left, right):
    return sum(left[i][j] * right[j][i] for i, j in product(range(2), repeat=2))


def check(observables, amplitudes):
    n = len(amplitudes)
    total_weight = sum(a*a for a in amplitudes)
    weights = [Fraction(a*a, total_weight) for a in amplitudes]
    mean = {}
    second_moment = [Fraction(0) for _ in weights]
    total_probability = Fraction(0)
    max_norm = Fraction(0)
    for i, j in combinations(range(n), 2):
        q = (weights[i] + weights[j]) / (n-1)
        gram_scale = Fraction(amplitudes[i] * amplitudes[j], total_weight)
        sample_scale = gram_scale / q
        max_norm = max(max_norm, sample_scale)
        mean[i, j] = Fraction(0)
        for first, second in product((-1, 1), repeat=2):
            p = outcome_projector(observables[i], first)
            r = outcome_projector(observables[j], second)
            # At normalized trace the sequential outcome probability is tr(P R P)/2.
            probability = q * trace_product(p, r) / 2
            assert probability >= 0
            total_probability += probability
            value = first * second * sample_scale
            mean[i, j] += probability * value
            second_moment[i] += probability * value**2
            second_moment[j] += probability * value**2
        target = gram_scale * trace_product(observables[i], observables[j]) / 2
        assert mean[i, j] == target

    assert total_probability == 1
    assert max_norm <= Fraction(n-1, 2)
    assert max(second_moment) <= n-1
    return max_norm, max(second_moment)


if __name__ == "__main__":
    x, z = qubit(1, 0), qubit(0, 1)
    assert check([x, z], [1, 1]) == (Fraction(1, 2), Fraction(1, 4))
    observables = [x, z, qubit(-1, 0), qubit(Fraction(3, 5), Fraction(4, 5))]
    norm, second = check(observables, [1, 2, 3, 8])
    assert (norm, second) == (Fraction(18, 13), Fraction(509792, 1048645))
    print(f"All pair means exact. Four-site maximum sample norm {norm}, "
          f"maximum diagonal second moment {second}.")
