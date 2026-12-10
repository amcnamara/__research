"""Forward extraction and report probabilities for the four-column SAT shift calibration."""

from fractions import Fraction

from received_two_phase_sat_shift_formulas import paired_quadratic, permutation


def recovered_second_primary(width, first_bit):
    """Recover all bits of the second SAT primary from the first sign."""
    if width < 8 or width % 4:
        raise ValueError("the calibration requires even equal halves of width at least four")
    half = width // 2

    def corrected_first(x):
        first_form = (x & 3).bit_count() % 2
        second_form = (x & 6).bit_count() % 2
        return first_bit(x, 0) ^ (first_form & second_form)

    # Use one common low direction. The inverse triangular suffix ignores bit zero.
    base = corrected_first(1)
    translation = 0
    for j in range(1, width):
        translation |= (base ^ corrected_first(1 | (1 << j))) << j
    high = permutation(translation, width, inverse=True) >> half
    translation |= base ^ paired_quadratic(high, half)

    return permutation(translation, width, inverse=True)


def shifted_sat_primary(width, first_bit, second_bit):
    """Return (first parity, full second primary) on the three registered error patterns."""
    full = recovered_second_primary(width, first_bit)
    translation = permutation(full, width)
    # v has low part one and high part zero, outside both registered damage sets.
    parity = second_bit(translation ^ 3, 1)
    return parity, full


def projected_numerators(half, illuminated_errors):
    """Return the integer numerators at each offset (parity, high) with common denominator 8 M².

    The four error rows are ordered by relative frequency 0,3,6,5. Each entry
    lists the high addresses flipped on the illuminated low-zero slice.
    """
    size = 1 << half
    if len(illuminated_errors) != 4:
        raise ValueError("expected the four labelled columns")
    spectra = []
    for changed in illuminated_errors:
        changed = set(changed)
        if any(h < 0 or h >= size for h in changed):
            raise ValueError("error outside the illuminated slice")
        values = [1 - 2 * (i in changed) for i in range(size)]
        step = 1
        while step < size:
            for start in range(0, size, 2 * step):
                for j in range(start, start + step):
                    left, right = values[j], values[j + step]
                    values[j], values[j + step] = left + right, left - right
            step *= 2
        spectra.append(values)
    numerators = {}
    for d, (first, second, third, fourth) in enumerate(zip(*spectra, strict=True)):
        numerators[0, d] = (first + second) ** 2 + (third + fourth) ** 2
        numerators[1, d] = (first - second) ** 2 + (third - fourth) ** 2
    return numerators


def first_choice_margin(half, used):
    """Minimum guaranteed signed margin from the correct report over every rival."""
    size = 1 << half
    return 1 - Fraction(used, size)
