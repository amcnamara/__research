"""Compare exact orbit Fourier scores with mutual information of sampled orbit images."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log2
from random import Random

from orbit_states_for_syndrome_error_windows import dot, partitions


def entropy(law):
    return -sum(float(p) * log2(float(p)) for p in law.values() if p)


def channel(orbit, size, direction, lift_bit):
    """Distinguish two uniform orbits by a fair input bit, with public syndrome."""
    orbit_sizes = Counter(orbit)
    joint, marginal = Counter(), Counter()
    disjoint = 0
    for s in range(size):
        endpoints = (s, (s ^ direction) + lift_bit * size)
        disjoint += orbit[endpoints[0]] != orbit[endpoints[1]]
        for bit, endpoint in enumerate(endpoints):
            label = orbit[endpoint]
            weight = F(1, 2 * size * orbit_sizes[label])
            for output, output_label in enumerate(orbit):
                if output_label == label:
                    joint[s, bit, output] += weight
                    marginal[s, output] += weight
    assert sum(joint.values()) == sum(marginal.values()) == 1
    exact = F(disjoint, size)
    assert abs(1 + entropy(marginal) - entropy(joint) - float(exact)) < 1e-10
    return exact


def character_masses(orbit, size):
    # The extra independent physical bit tests directions outside the syndrome span.
    weights = []
    for x in range(2 * size):
        amplitudes = Counter()
        for s in range(size):
            sign = (-1) ** dot(s, x)
            amplitudes[orbit[s]] += sign
            amplitudes[orbit[s + size]] -= sign
        weights.append(F(sum(a*a for a in amplitudes.values()), 4 * size**2))
    return weights


def check():
    rng = Random(49132)
    categories = Counter()
    moment_checks = product_checks = 0
    for trial in range(48):
        size = 8
        generators = []
        for _ in range(trial % 7):
            direction = rng.randrange(1, size)
            form = rng.choice([a for a in range(size) if not dot(a, direction)])
            constant = rng.randrange(2)
            signed_direction = direction + size * rng.randrange(2)
            generators.append([s ^ (signed_direction if dot(s % size, form) ^ constant else 0)
                               for s in range(2 * size)])
        orbit = partitions(2 * size, generators)
        weights = character_masses(orbit, size)
        good_mass = F(sum(orbit[s] != orbit[s + size] for s in range(size)), size)
        assert sum(weights) == good_mass
        categories['empty' if not good_mass else 'all' if good_mass == 1 else 'partial'] += 1
        moments = []
        for u in range(2 * size):
            expected = sum(w * (-1)**dot(x, u) for x, w in enumerate(weights))
            actual = channel(orbit, size, u, 1) - channel(orbit, size, u, 0) if u < size else F(0)
            assert actual == expected
            moments.append(actual)
            moment_checks += 1
        tests = [
            [int(x % 8 != 3) for x in range(2 * size)],
            [int(dot(x, 11) == 1) for x in range(2 * size)],
            [int(x & 9 != 9) for x in range(2 * size)]
        ]
        for length in (1, 2, 3):
            total = F(0)
            for visit in product(tests, repeat=length):
                passes = [int(all(test[x] for test in visit)) for x in range(2 * size)]
                coeff = [F(sum(bit * (-1)**dot(x, u) for x, bit in enumerate(passes)), 2 * size)
                         for u in range(2 * size)]
                transferred = sum(a * mu for a, mu in zip(coeff, moments))
                assert transferred == sum(w*b for w, b in zip(weights, passes))
                total += transferred
                product_checks += 1
            v = F(3, 4)
            directly = sum(w*(F(sum(test[x] for test in tests), len(tests))**length - v**length)
                           for x, w in enumerate(weights))
            assert total / len(tests)**length - good_mass * v**length == directly
    assert len(categories) == 3
    print("good syndrome mass by model:", dict(categories))
    print("unnormalized character moments and native all-pass expansions:", moment_checks, product_checks)


if __name__ == '__main__':
    check()
