"""Exact parity-sector masses for collective measurements of masked query pairs."""

from fractions import Fraction
from math import comb, isqrt, perm


def completion_rows(names, copies):
    """Counts for a fixed set of mismatched names and remaining active-slot parity.

    An inactive record has multiplicity names**2. Every ordered active pair
    has multiplicity one. A row maps the (even) mismatch size to counts for
    even and odd remaining active-slot parity.
    """
    if type(names) is not int or names < 1 or type(copies) is not int or copies < 0:
        raise ValueError("positive name count and nonnegative copy count required")
    previous = {0: (1, 0)}
    yield previous
    zero = (0, 0)
    for left in range(1, copies + 1):
        current = {}
        for w in range(0, min(names, 2 * left) + 1, 2):
            down = w * (w - 1)
            stay = w * (names - w + 1) + (names - w) * (w + 1)
            up = (names - w) * (names - w - 1)
            low = previous.get(w - 2, zero)
            same = previous.get(w, zero)
            high = previous.get(w + 2, zero)
            current[w] = tuple(names**2 * same[p] + down * low[1 - p]
                               + stay * same[1 - p] + up * high[1 - p] for p in (0, 1))
        yield current
        previous = current


def sector_totals(names, copies):
    """Integer masses after grouping all parity sets of the same cardinality."""
    # Discard earlier rows when only the normalization is requested.
    for row in completion_rows(names, copies):
        pass
    return {w: (comb(names, w) * even, comb(names, w) * odd)
            for w, (even, odd) in row.items()}


def distance_interval(names, copies, bits=40):
    """Enclose the optimum trace distance with additive width at most 2**-bits."""
    if type(bits) is not int or bits < 0:
        raise ValueError("the accuracy must be a nonnegative integer")
    totals = sector_totals(names, copies)
    normalizer = (2 * names**2) ** copies
    precision = bits + (len(totals) - 1).bit_length()
    scale = 1 << precision
    low = high = 0
    for even, odd in totals.values():
        radicand = (4 * even * odd) << (2 * precision)
        floor = isqrt(radicand) // normalizer
        low += floor
        high += floor + int((floor * normalizer)**2 != radicand)
    return Fraction(low, scale), Fraction(high, scale)


def balanced_eigenvalues(names, copies):
    """Multiplicity and the two normalized Gram eigenvalues on a balanced sign table."""
    if type(names) is not int or names < 2 or names % 2 or type(copies) is not int or copies < 0:
        raise ValueError("an even positive name count and nonnegative copy count are required")
    half = names // 2
    degree = min(2 * copies, half)
    denominator = 2 * (2 * names**2)**copies
    values = []
    for overlap in range(degree + 1):
        square = (4 * overlap - names)**2
        same = (names**2 + square)**copies
        opposite = (names**2 - square)**copies
        values.append((same + opposite, same - opposite))
    coefficients = []
    while values:
        coefficients.append(values[0])
        values = [(b[0] - a[0], b[1] - a[1]) for a, b in zip(values, values[1:])]
    result = []
    for i in range(degree + 1):
        even = odd = Fraction(0)
        for j in range(i, degree + 1):
            numerator = comb(half - i, j - i) * perm(half, j) * perm(half, i)
            multiplier = Fraction(numerator, perm(names, i + j))
            even += coefficients[j][0] * multiplier
            odd += coefficients[j][1] * multiplier
        multiplicity = comb(names, i) - (comb(names, i - 1) if i else 0)
        result.append((multiplicity, even / denominator, odd / denominator))
    return result


def balanced_distance_interval(names, copies, bits=40):
    """Rigorous interval for the optimum when exactly half the physical atoms are low."""
    if type(bits) is not int or bits < 0:
        raise ValueError("the accuracy must be a nonnegative integer")
    spectrum = balanced_eigenvalues(names, copies)
    scale = 1 << (bits + (len(spectrum) - 1).bit_length())
    low = high = 0
    for size, even, odd in spectrum:
        square = 4 * size**2 * even * odd * scale**2
        floor = isqrt(square.numerator // square.denominator)
        low += floor
        high += floor + int(floor**2 != square)
    return Fraction(low, scale), Fraction(high, scale)


def _choose(masses, rng):
    ticket = rng.randrange(sum(masses))
    for i, mass in enumerate(masses):
        if ticket < mass:
            return i
        ticket -= mass
    raise AssertionError("unreachable ticket")


def _name(take_inside, mismatch, names, rng):
    ordered = sorted(mismatch)
    if take_inside:
        return ordered[rng.randrange(len(ordered))]
    position = rng.randrange(names - len(ordered))
    for occupied in ordered:
        if occupied > position:
            break
        position += 1
    return position


def conditioned_record(names, rows, parity_set, parity, rng):
    """Draw the positive sector's squared amplitudes without enumerating names."""
    mismatch = set(parity_set)
    if (any(type(x) is not int or not 0 <= x < names for x in mismatch)
            or parity not in (0, 1) or not rows[-1].get(len(mismatch), (0, 0))[parity]):
        raise ValueError("empty or invalid sector")
    result = []
    for previous in reversed(rows[:-1]):
        w = len(mismatch)
        residual = 1 - parity

        def last(size):
            return previous.get(size, (0, 0))[residual]

        def one_left(size):
            return size * last(size - 1) + (names - size) * last(size + 1)

        blank = names**2 * previous.get(w, (0, 0))[parity]
        branch = _choose((blank, w * one_left(w - 1),
                          (names - w) * one_left(w + 1)), rng)
        if branch == 0:
            result.append(None)
            continue
        first = _name(branch == 1, mismatch, names, rng)
        mismatch.symmetric_difference_update((first,))
        w = len(mismatch)
        inside = _choose((w * last(w - 1), (names - w) * last(w + 1)), rng) == 0
        second = _name(inside, mismatch, names, rng)
        mismatch.symmetric_difference_update((second,))
        result.append((first, second))
        parity = residual
    assert not mismatch and parity == 0
    return tuple(result)
