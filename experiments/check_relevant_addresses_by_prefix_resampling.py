"""Exact controls for finding relevant table addresses by prefix resampling."""
from collections import Counter
from fractions import Fraction
from itertools import product


def walsh(values):
    result = [1 - 2 * value for value in values]
    step = 1
    while step < len(result):
        for start in range(0, len(result), 2 * step):
            for i in range(start, start + step):
                a, b = result[i], result[i + step]
                result[i], result[i + step] = a + b, a - b
        step *= 2
    return result


def mismatch(values, group, masks):
    """Use two independent draws from masks, sharing the first outside group."""
    inside = Counter()
    for word, count in masks.items():
        inside[word & group] += count
    weight = sum(masks.values())
    errors = sum(count * multiplicity
                 for word, count in masks.items()
                 for part, multiplicity in inside.items()
                 if values[word] != values[(word & ~group) | part])
    return Fraction(errors, weight * weight)


def recover(names, width, test):
    """Only test sees names indirectly through the table computation."""
    found = set()
    stack = [(0, 0)]
    while stack:
        prefix, length = stack.pop()
        group = sum(1 << i for i, name in enumerate(names)
                    if name >> (width - length) == prefix)
        if not test(group):
            continue
        if length == width:
            found.add(prefix)
        else:
            stack.extend(((2 * prefix, length + 1), (2 * prefix + 1, length + 1)))
    return found


def exhaustive_four():
    groups = [15, 3, 12, 1, 2, 4, 8]
    counts = Counter()
    weak_masks = Counter(x for x in range(16) if x.bit_count() % 2 == 0)
    witness = None
    for table in range(65536):
        values = [(table >> x) & 1 for x in range(16)]
        coefficients = walsh(values)
        degree = max((i.bit_count() for i, c in enumerate(coefficients) if c), default=0)
        relevant = sum(1 << i for i in range(4)
                       if any(values[x] != values[x ^ (1 << i)] for x in range(16)))
        assert not relevant or relevant.bit_count() <= degree * 2 ** (degree - 1)
        for group in groups:
            buckets = Counter(x & ~group for x, val in enumerate(values) if val)
            size = 1 << group.bit_count()
            numerator = sum(2 * c * (size - c) for c in buckets.values())
            # Disagreeing ordered independent completions in their shared fiber.
            denominator = 16 * size
            weight = sum(c * c for i, c in enumerate(coefficients) if i & group)
            assert numerator * 512 == denominator * weight
            if relevant & group:
                assert numerator * (1 << degree) >= denominator
            else:
                assert numerator == 0
            if degree == 2 and witness is None:
                if mismatch(values, group, weak_masks) != Fraction(numerator, denominator):
                    witness = (table, group)
            counts[degree] += 1
    assert witness is not None
    return sum(counts.values()), witness


def gf8(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 11
    return value


def small_seed_check():
    masks = Counter()
    for coeffs in product(range(8), repeat=4):
        mask = 0
        for x in range(8):
            y = 0
            for c in coeffs:
                y = gf8(x, y) ^ c
            mask |= (y & 1) << x
        masks[mask] += 1
    fair = Counter(range(256))
    # The four-coordinate total nonmonotone function has sign (ab+ac+db-dc)/2.
    indices = [0, 1, 6, 7]
    values = []
    for word in range(256):
        a, b, c, d = [1 - 2 * ((word >> i) & 1) for i in indices]
        sign = (a*b + a*c + d*b - d*c) // 2
        assert sign in (-1, 1)
        values.append(int(sign < 0))
    for group in range(256):
        assert mismatch(values, group, masks) == mismatch(values, group, fair)
    return len(masks), len(fair)


def nae_tree_controls():
    def nae(x, y, z):
        return int(not x == y == z)
    for width, expected_degree in ((3, 2), (9, 4)):
        values = []
        for word in range(1 << width):
            level = [(word >> i) & 1 for i in range(width)]
            while len(level) > 1:
                level = [nae(*level[i:i + 3]) for i in range(0, len(level), 3)]
            values.append(level[0])
        degree = max(i.bit_count() for i, c in enumerate(walsh(values)) if c)
        # Changing any individual leaf toggles the root at the all-zero word.
        assert degree == expected_degree and all(values[1 << i] for i in range(width))
    return (3, 2), (9, 4)


def named_controls():
    names = [3, 2**48 + 11, 2**77 + 4, 2**84 + 3, 2**90 + 15, 2**96 - 13]
    # One selector, two data bits and a parity bit. The other two sites are idle.
    values = [((x >> (1 + (x & 1))) ^ (x >> 3)) & 1 for x in range(64)]
    fair = Counter(range(64))
    recovered = recover(names, 96, lambda group: mismatch(values, group, fair) > 0)
    assert recovered == set(names[:4])
    for x in range(64):
        assert values[x] == values[x & 15]
    for degree in range(1, 11):
        values = [0] * ((1 << degree) - 1) + [1]
        assert mismatch(values, 1, Counter(range(1 << degree))) == Fraction(1, 1 << degree)
    # A query at a random coordinate distinguishes empty from full-density >= 3/4.
    # A half-full table has acceptance 1/2; the total decision premise fails.
    assert Fraction((0b00001111).bit_count(), 8) == Fraction(1, 2)
    return len(recovered)


if __name__ == "__main__":
    print("Four-variable function/prefix checks and weak-mask counterexample:", exhaustive_four())
    print("Distinct cubic-field masks and unrestricted masks:", small_seed_check())
    print("Relevant 96-bit addresses recovered:", named_controls())
    print("NAE zero certificate widths and degrees:", nae_tree_controls())
