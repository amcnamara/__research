"""Exact paired-control statistics and Fourier identities for finite samplers."""

from fractions import Fraction
from itertools import product
from math import prod


def parity(x):
    return x.bit_count() % 2


def sign(bit):
    return 1 - 2 * bit


def expectation(values):
    items = list(values)
    return Fraction(sum(items), len(items))


def walsh(values):
    return [expectation(value * sign(parity(w & x)) for x, value in enumerate(values))
            for w in range(len(values))]


def displacements(rows, kernel):
    controls = len(rows)
    return [expectation(sign(r ^ t) * kernel(y, z)
                        for s in range(controls)
                        for y, r in rows[s] for z, t in rows[s ^ v])
            for v in range(controls)]


def order_three(x, width):
    y = 0
    for j in range(0, width, 2):
        a = (x >> j) & 1
        b = (x >> (j + 1)) & 1
        y |= (b | ((a ^ b) << 1)) << j
    return y


def charts():
    shifts = decoded = perturbations = 0
    n = 3
    for width in (2, 4, 6):
        size = 1 << width
        for h in range(size):
            assert sum(order_three(u, width) == (u ^ h) for u in range(size)) == 1
            shifts += 1
    # Include a nonlinear label orientation and perturb one private output.
    width = 4
    size = 1 << width

    def orientation(y):
        return parity(y) ^ int(y & 3 == 3)

    for w in range(1 << n):
        rows = []
        for s in range(1 << n):
            labels = [order_three(u, width) if s & 1 else u for u in range(size)]
            rows.append([(y, orientation(y) ^ parity(w & s)) for y in labels])
        kernel = lambda y, z: sign(orientation(y) ^ orientation(z))
        for k, bias in [(kernel, 1), (lambda y, z: -kernel(y, z), -1),
                        (lambda y, z: int(y == z), Fraction(1, size))]:
            actual = displacements(rows, k)
            assert actual == [bias * sign(parity(w & v)) for v in range(1 << n)]
            recovered = sum((actual[0] * actual[1 << j] < 0) << j for j in range(n))
            assert recovered == w
            decoded += 1
        ideal = displacements(rows, kernel)
        y, bit = rows[0][0]
        rows[0][0] = (y, bit ^ 1)
        changed = displacements(rows, kernel)
        tau = Fraction(1, size << n)
        assert all(abs(a - b) <= 4 * tau for a, b in zip(ideal, changed))
        perturbations += len(ideal)
    return shifts, decoded, perturbations


def fourier_controls():
    controls, private, labels = 8, 4, 4
    prefixes = moments = signed = scores = 0
    for seed in range(5):
        rows = [[((s * u + (s ^ seed) + u * u) % labels, parity((u + s) & (s ^ seed)))
                 for u in range(private)] for s in range(controls)]
        # A bounded, generally indefinite and nonsymmetric comparison.
        def kernel(y, z):
            return Fraction(((y + seed) * (z + 1) + y - z) % 5 - 2, 2)
        values = displacements(rows, kernel)
        coefficients = walsh(values)
        spectral_mass = [x * x for x in coefficients]
        for w in range(controls):
            mu = [expectation(sign(r ^ parity(w & s)) * (z == label)
                              for s in range(controls) for z, r in rows[s])
                  for label in range(labels)]
            assert coefficients[w] == sum(mu[y] * mu[z] * kernel(y, z)
                                          for y in range(labels) for z in range(labels))
            signed += 1
        for j in range(4):
            mask = (1 << j) - 1
            for p in range(1 << j):
                query = expectation(sign(parity(p & (a ^ b))) * values[c | a] * values[c | b]
                                    for c in range(0, controls, 1 << j)
                                    for a in range(1 << j) for b in range(1 << j))
                assert query == sum(m for w, m in enumerate(spectral_mass) if w & mask == p)
                prefixes += 1
        shifts = [expectation(values[d] * values[d ^ v] for d in range(controls))
                  for v in range(controls)]
        for v in range(controls):
            assert shifts[v] == sum(m * sign(parity(w & v)) for w, m in enumerate(spectral_mass))
            moments += 1
        tests = [lambda w: w & 3 != 0, lambda w: parity(w & 5) == 0,
                 lambda w: w >> 1 != 2]
        for pair in product(tests, repeat=2):
            passed = [int(all(test(w) for test in pair)) for w in range(controls)]
            assert sum(a * b for a, b in zip(walsh(passed), shifts)) == sum(
                m * a for m, a in zip(spectral_mass, passed))
            scores += 1
    return signed, prefixes, moments, scores


def product_obstruction():
    n = 3
    words = range(1 << n)
    full = (1 << n) - 1
    guards = 0
    # These characters span every comparison of arbitrary paired blocks.
    for a, b in product(words, repeat=2):
        contrast = expectation(sign(parity(y) ^ parity(z) ^ parity(a & y) ^ parity(b & z))
                               for y in words for z in words)
        assert contrast == int(a == full and b == full)
        guards += 1
    local = [lambda y, z: 1 if y == z else 0,
             lambda y, z: sign(y ^ z), lambda y, z: 1 - 2 * (y & z)]
    measured = expectation(sign(parity(y ^ z)) * prod(
        f((y >> i) & 1, (z >> i) & 1) for i, f in enumerate(local))
        for y in words for z in words)
    assert measured == prod(expectation(sign(y ^ z) * f(y, z) for y, z in product(range(2), repeat=2))
                            for f in local)
    return guards


if __name__ == "__main__":
    print("Coin translations, full chart decodes, perturbed shifts:", *charts())
    print("Signed coefficients, prefix masses, shift moments, native score checks:", *fourier_controls())
    print("Product contrast characters:", product_obstruction())
