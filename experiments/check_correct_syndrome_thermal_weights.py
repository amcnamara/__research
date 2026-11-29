"""Check integer multiplicities on genuine site words and included-row path bounds."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from math import log, log2


EDGES = tuple(combinations(range(4), 2))


def edge_errors(spins):
    return tuple(((spins >> i) ^ (spins >> j)) & 1 for i, j in EDGES)


def one_cell():
    # Each quotient spin is the parity of thirty separate physical sites.
    spectra = Counter(sum(edge_errors(x)) for x in range(16))
    assert spectra == {0: 2, 3: 8, 4: 6}
    affine = []
    for slope in range(4):
        for intercept in range(2):
            affine.append(sum((intercept ^ ((v & slope).bit_count() % 2) ^ (v == 3)) << v
                              for v in range(4)))
    assert len(set(affine)) == 8
    assert all(sum(edge_errors(x)) == 3 for x in affine)
    for i in range(6):
        assert sum(edge_errors(x)[i] for x in affine) == 4
    # Exact normalizers on all one-row calibration faces, including nonuniform weights.
    for i, w in product(range(6), (Fraction(1, 256), Fraction(3, 7), Fraction(5, 4))):
        assert sum(w ** edge_errors(x)[i] for x in range(16)) == 2 * sum(
            w ** edge_errors(x)[i] for x in affine)
    # The four-spin fields include the constant gauge. Their stabilizer has index two.
    # Superincreasing dyadic exponents at this tiny size encode each multivariate monomial.
    weights = {x: Fraction(1, 2 ** sum(bit << i for i, bit in enumerate(edge_errors(x))))
               for x in range(16)}
    stable = []
    for g in range(16):
        assert sum(weights[x ^ g] - weights[x] for x in range(16)) == 0
        difference = sum(weights[x ^ g] - weights[x] for x in affine)
        preserved = {x ^ g for x in affine} == set(affine)
        assert (difference == 0) == preserved
        if preserved:
            stable.append(g)
    assert len(stable) == 8
    return spectra


def altered_cell_multiplicities(count=4):
    """Return the quotient error table and the frozen 0/1/2 density from the audit."""
    # Quotient out the all-ones spin in each cell by setting its first spin to zero.
    # The slope translations preserve every single edge's full hot projection.
    slopes = tuple(sum(((v & s).bit_count() % 2) << (v - 1) for v in (1, 2, 3))
                   for s in range(4))
    outcomes = {x: edge_errors(x << 1) for x in range(8)}
    costs = {x: sum(mask) for x, mask in outcomes.items()}
    seen = set()
    bad, good = [], []
    cutoff = 6 * count // 4
    for x in product(range(8), repeat=count):
        if x in seen:
            continue
        orbit = [tuple(v ^ s for v in x) for s in slopes]
        seen.update(orbit)
        target = bad if min(sum(costs[v] for v in y) for y in orbit) <= cutoff else good
        target.append(orbit)
    assert 0 < len(bad) < len(good)
    multiplicities = {y: 1 + (index < len(bad))
                      for index, orbit in enumerate(good) for y in orbit}
    return outcomes, len(bad), len(good), multiplicities


def more_cells(count=4):
    outcomes, removed, surviving, multiplicities = altered_cell_multiplicities(count)
    size = 8 ** count
    cutoff = 6 * count // 4
    assert sum(multiplicities.values()) == size
    assert min(sum(sum(outcomes[v]) for v in y) for y in multiplicities) > cutoff
    errors = {y: tuple(bit for v in y for bit in outcomes[v])
              for y in product(range(8), repeat=count)}
    for i in range(6 * count):
        assert sum(mult * errors[y][i] for y, mult in multiplicities.items()) == size // 2
    triangle_checks = 0
    for v in range(8):
        for tri in combinations(range(4), 3):
            assert sum(outcomes[v][EDGES.index(edge)] for edge in combinations(tri, 2)) % 2 == 0
            triangle_checks += 1
    # Each cell's triangles generate its full dependency space. Verify all local dependencies.
    dual = [z for z in range(64) if all(
        sum(b for i, b in enumerate(mask) if z & (1 << i)) % 2 == 0
        for mask in outcomes.values())]
    assert len(dual) == 8
    true_spectrum = Counter(map(sum, errors.values()))
    fake_spectrum = Counter()
    for y, mult in multiplicities.items():
        fake_spectrum[sum(errors[y])] += mult
    with localcontext() as ctx:
        ctx.prec = 50
        w = Decimal(1) / 256
        def integrated(spectrum):
            normalized = sum(n * w ** c for c, n in spectrum.items()) / size
            return normalized.ln() / (6 * count * w.ln())
        real, edited = map(integrated, (true_spectrum, fake_spectrum))
        assert real < Decimal('.063') and edited > Decimal('.25')
    return removed, surviving, str(real)[:14], str(edited)[:14], triangle_checks


def temperature_stability():
    # Positive densities on four spins, followed by a two-parity pin on those spins.
    beta = log(256)
    tests = 0
    for signing in range(64):
        values = {x: sum(b ^ ((signing >> i) & 1) for i, b in enumerate(edge_errors(x)))
                  for x in range(16)}
        weights = {x: Fraction(1, 256) ** cost for x, cost in values.items()}
        actual = sum(weights.values()) / 16
        densities = {x: 1 + (x * 7 + signing) % 4 for x in range(16)}
        approx = sum(densities[x] * weights[x] for x in weights) / sum(densities.values())
        edge_bound = sum(max(abs(log(densities[x] / densities[x ^ (1 << j)]))
                             for x in range(16)) for j in range(4))
        assert abs(log(approx / actual)) <= edge_bound + 1e-12
        # Two independent checks have independent pivot columns 0 and 1.
        for rhs in range(4):
            fiber = [x for x in weights if ((x & 5).bit_count() % 2) +
                     2 * ((x & 10).bit_count() % 2) == rhs]
            normalized = sum(weights[x] for x in fiber) / len(fiber)
            touched = sum(i < 2 or j < 2 for i, j in EDGES)
            assert abs(log(normalized / actual)) <= beta * touched + 1e-12
            tests += 1
    return tests


def constants():
    # Strict rational-safe elementary bounds: ln(2)<1 and e<3.
    assert Fraction(1, 61440) - Fraction(1, 100000) > Fraction(1, 200000)
    assert 3 * 3 * 10**8 < 2**30
    assert Fraction(30, 10**8) < Fraction(1, 10**5)
    clean_upper = 25 / 208 + 30 * 2**-50 + .5e-9
    clean_lower = -log(.5035 + (1 - .5035) / 256) / log(256) - 1e-9
    assert clean_upper + 1 / 8192 + .0012 < .12162 < clean_lower - 1 / 8192 - .0012
    assert log2(3 * 3 * 10**8) < 30


if __name__ == '__main__':
    constants()
    print('Positive prior and fixed-pin comparisons', temperature_stability())
    print('Single-cell quotient spectrum', dict(one_cell()))
    print('Four-cell deleted and surviving classes, true and modified risk, triangle checks',
          more_cells())
