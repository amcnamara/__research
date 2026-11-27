"""Exhaust the two guarded controls and measure the physical path recording a spin."""

from collections import Counter
from fractions import Fraction
from itertools import product


def control(extra_pin):
    rows = [(2, 3, 4), (2, 4, 5), (2, 5, 3), (0, 1, 3)]
    if extra_pin:
        rows.append((0, 2, 3))
    rows.extend((1, i, i + 1) for i in range(6, 18, 2))
    masks = [sum(1 << i for i in row) for row in rows]
    counts = Counter()
    for word in range(1 << 18):
        deficit = sum(((word & mask).bit_count() - 1) ** 2 for mask in masks)
        counts[deficit, word & 1] += 1

    # A physical length-three path has masses 13 (equal) and 14 (different).
    # All common factors cancel. A unit of old cut deficit multiplies by
    # (13/14)**702, so one denominator works for the entire histogram.
    depth = max(deficit for deficit, _ in counts)
    numerator = denominator = 0
    for (deficit, marked), count in counts.items():
        weight = count * 13 ** (702 * deficit) * 14 ** (702 * (depth - deficit))
        if marked:
            numerator += 13 * weight
            denominator += 5 * 13 * weight
        else:
            numerator += 2 * 14 * weight
            denominator += 4 * 14 * weight
    return (counts[0, 0], counts[0, 1]), 10**8 * numerator // denominator


def endpoint_check():
    cases = 0
    for length in (3, 5, 7, 9):
        x = Fraction(1, 3 ** (length - 1))
        for end in (0, 1):
            total = first = last = 0
            for interior in product((0, 1), repeat=length - 1):
                path = (0, *interior, end)
                weight = 2 ** sum(a != b for a, b in zip(path, path[1:]))
                first += weight * (interior[0] != 0)
                last += weight * (interior[-1] != end)
                total += weight
            signed = x if end else -x
            assert Fraction(first, total) == Fraction(last, total) == 2 * (1 + signed) / (3 + signed)
            assert Fraction(first, total) >= Fraction(8, 13)
            cases += 1
    return cases


if __name__ == "__main__":
    for extra_pin, expected in [(False, ((1, 64), 20398481)), (True, ((1, 0), 49999999))]:
        result = control(extra_pin)
        assert result == expected
        print("optimum counts and floor of scaled probe probability", result)
    print("conditional endpoint laws", endpoint_check())
