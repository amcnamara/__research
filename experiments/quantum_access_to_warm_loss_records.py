"""Exact finite Gram matrices and phase-oracle controls on warmed ternary records."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod


def row_images(n, rows):
    masks = [sum(1 << i for i in row) for row in rows]
    return [sum(((x & a).bit_count() % 2) << j for j, a in enumerate(masks))
            for x in range(1 << n)]


def local_label(x, sites):
    return sum(((x >> i) & 1) << j for j, i in enumerate(sites))


def masks_on(sites):
    return [sum(((a >> j) & 1) << i for j, i in enumerate(sites))
            for a in range(1 << len(sites))]


def gram(by_environment):
    entries = Counter()
    for amplitudes in by_environment.values():
        for a, v in amplitudes:
            for b, w in amplitudes:
                entries[a, b] += v*w
    trace = sum(v for (a, b), v in entries.items() if a == b)
    return {k: F(v, trace) for k, v in entries.items() if v}


def literal_reduction(image, sign, sites, amplitudes, record):
    """Trace out all old sites outside the requested subsystem."""
    marked = sum(1 << i for i in sites)
    groups = defaultdict(list)
    for x, pattern in enumerate(image):
        y = pattern ^ sign
        groups[x & ~marked].append(((local_label(x, sites), record(y)), amplitudes[y]))
    return gram(groups)


def independent_reference(image, sites, amplitudes, record):
    """Trace the independent failure bits after applying the local syndrome shift."""
    groups = defaultdict(list)
    for a, x in enumerate(masks_on(sites)):
        for y, amplitude in enumerate(amplitudes):
            groups[y ^ image[x]].append(((a, record(y)), amplitude))
    return gram(groups)


def derivative_matrix(image, sign, sites, amplitudes):
    entries = Counter()
    norm = sum(amplitudes[b ^ sign]**2 for b in image)
    masks = masks_on(sites)
    for x, pattern in enumerate(image):
        a = local_label(x, sites)
        y = pattern ^ sign
        for b, mask in enumerate(masks):
            toggled = image[masks[a] ^ mask]
            delta_score = toggled.bit_count()-2*(y & toggled).bit_count()
            yp = y ^ toggled
            assert yp.bit_count() == y.bit_count()+delta_score
            key = ((a, y.bit_count()), (b, y.bit_count()+delta_score))
            entries[key] += amplitudes[y]*amplitudes[yp]
    return {k: F(v, norm) for k,v in entries.items() if v}


def oracle_coefficients(image, sign, sites, amplitudes, record):
    """Classical score and a two-index phase coefficient for the one-query channel."""
    mask = sum(1 << i for i in sites)
    coeffs = Counter()
    denom = 0
    for x, pattern in enumerate(image):
        y = pattern ^ sign
        weight = amplitudes[y]**2
        coeffs[record(y)] += (-1)**((mask & x).bit_count() % 2)*weight
        denom += weight
    return {k: F(v, denom) for k, v in coeffs.items() if v}


def exact_matrices():
    cases = (
        (7, [(0,1,2), (0,3,4), (0,5,6)], True),
        (8, [(0,1,2), (0,3,4), (1,3,5), (2,4,5), (0,6,7)], False),
    )
    matrices = phases = interference = deviations = 0
    for n, rows, independent in cases:
        image = row_images(n, rows)
        factors = [(15,16), (31,32), (1,1), (15,16), (31,32)][:len(rows)]
        amps = [prod(a if y >> j & 1 else b for j, (a, b) in enumerate(factors))
                for y in range(1 << len(rows))]
        for size in range(3):
            for sites in combinations(range(n), size):
                reference = independent_reference(image, sites, amps, int.bit_count)
                for sign in range(1 << len(rows)) if independent else (0, 1, 5):
                    state = literal_reduction(image, sign, sites, amps, int.bit_count)
                    assert state == derivative_matrix(image, sign, sites, amps)
                    coeff = oracle_coefficients(image, sign, sites, amps, int.bit_count)
                    if independent:
                        assert state == reference
                        if sites:
                            assert not coeff
                    else:
                        deviations += state != reference
                    matrices += 1
                    phases += 1
        for word in range(1 << n):
            for j, (i, h, k) in enumerate(rows):
                left, right = (-1)**((word >> i) & 1), (-1)**((word >> h) & 1)
                first = int(left + right == 0)
                second = (word >> k) & 1
                assert (first ^ second) == ((image[word] >> j) & 1)
                interference += 1
    assert deviations
    return matrices, phases, interference


def all_temperature_tree():
    n = 7
    rows = [(0, 1, 2), (1, 3, 4), (2, 5, 6)]
    image = row_images(n, rows)
    assert len(set(image)) == 8
    kernel = [x for x, y in enumerate(image) if not y]
    # Includes hard zeros and a joint weight on all three labelled failures.
    profiles = ([5, 0, 7, 0, 0, 2, 0, 9], [1 + y.bit_count()**2 for y in range(8)])
    count = 0
    for width in range(3):
        for sites in combinations(range(n), width):
            assert {local_label(x, sites) for x in kernel} == set(range(1 << width))
            for amplitudes in profiles:
                identity = int
                state = literal_reduction(image, 0, sites, amplitudes, identity)
                phase = oracle_coefficients(image, 0, sites, amplitudes, identity)
                for sign in range(8):
                    assert state == literal_reduction(image, sign, sites, amplitudes, identity)
                    assert phase == oracle_coefficients(image, sign, sites, amplitudes, identity)
                    count += 1
    return count


if __name__ == "__main__":
    print("Reduced matrices, phase coefficients, two-query parities:", *exact_matrices())
    print("All-temperature labelled tree records:", all_temperature_tree())
