"""Finite truth tables for the raw functional ports and the isolation step."""

from fractions import Fraction
from itertools import product


BITS = (0, 1)


def passes(left, right_a, right_b):
    return left + right_a + right_b != 2


def cross_type_extensions(left, right):
    return sum(
        passes(1, right, s)
        and passes(1, right, t)
        and passes(left, 1 - s, 0)
        and passes(1 - left, t, 0)
        for s, t in product(BITS, repeat=2)
    )


def and_extensions(x, y, z):
    return sum(
        passes(x, y, z)
        and passes(1, z, z_copy)
        and passes(1, y, y_copy)
        and passes(0, z_copy, 1 - y_copy)
        for z_copy, y_copy in product(BITS, repeat=2)
    )


def check_ports():
    mux_tests = 0
    for left, right in product(BITS, repeat=2):
        assert cross_type_extensions(left, right) == (left == right)
        count = sum(
            cross_type_extensions(left, shared) * cross_type_extensions(right, shared)
            for shared in BITS
        )
        assert count == (left == right)
        mux_tests += 2
    for x, y, z in product(BITS, repeat=3):
        assert and_extensions(x, y, z) == (z == x * y)
        mux_tests += 1
    return mux_tests


def check_pad_section():
    # Edge controls alternate between the pad's false-literal test and the
    # mode's false-literal test. The only reversed endpoint belongs to a mode edge.
    for pad in BITS:
        edges = ((pad, 0, 0), (0, 0, 0), (pad, 0, 0), (0, 0, 1))
        assert all(passes(*edge) for edge in edges)
    return len(BITS)


def test_hashed_gate_circuit():
    # XOR = (x OR y) AND NOT (x AND y). Hash x XOR y to a specified bit.
    # Include two synchronized data copies and count *every* internal extension.
    comparisons = 0
    for x, y, chosen in product(BITS, repeat=3):
        count = 0
        for x_copy, y_copy, neither, both, result in product(BITS, repeat=5):
            count += (
                cross_type_extensions(x, x_copy)
                * cross_type_extensions(y, y_copy)
                * and_extensions(1 - x_copy, 1 - y_copy, neither)
                * and_extensions(x_copy, y_copy, both)
                * and_extensions(1 - neither, 1 - both, result)
                * passes(1, result, chosen)
            )
        assert count == (x ^ y == chosen)
        comparisons += 1
    return comparisons


def check_isolation():
    # Form the full distribution of realized zero fibers on F_2^3 by
    # intersecting uniform independent affine hyperplanes, retaining multiplicity.
    n = 3
    universe = (1 << (1 << n)) - 1
    one_row = [
        sum(1 << x for x in range(1 << n) if (x & linear).bit_count() % 2 == bias)
        for linear in range(1 << n)
        for bias in BITS
    ]
    counts = {universe: 1}
    verified = 0
    least_success = Fraction(1)
    for rows in range(1, n + 2):
        new_counts = {}
        for fiber, count in counts.items():
            for mask in one_row:
                narrowed = fiber & mask
                new_counts[narrowed] = new_counts.get(narrowed, 0) + count
        counts = new_counts
        total = sum(counts.values())
        assert total == len(one_row) ** rows
        for nonempty in range(1, universe + 1):
            size = nonempty.bit_count()
            if (size - 1).bit_length() + 1 != rows:
                continue
            good = sum(
                count for fiber, count in counts.items() if (fiber & nonempty).bit_count() == 1
            )
            probability = Fraction(good, total)
            predicted = Fraction(size, 2**rows) - Fraction(size * (size - 1), 2 ** (2 * rows))
            assert probability >= predicted >= Fraction(1, 8)
            least_success = min(least_success, probability)
            verified += 1
    assert verified == universe
    return verified, least_success


if __name__ == "__main__":
    print("Typed port, left/left wire and AND comparisons:", check_ports())
    print("Unit pad directions with constant right choices:", check_pad_section())
    print("Two-layer XOR hash counts including auxiliary bits:", test_hashed_gate_circuit())
    checked, smallest = check_isolation()
    print("Nonempty three-bit witness sets checked:", checked)
    print("Smallest optimal-row isolation probability:", smallest)
