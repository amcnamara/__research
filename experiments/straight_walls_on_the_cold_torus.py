"""Reverse importance moment for a straight winding repair on the four-row torus."""

from collections import Counter, defaultdict
from fractions import Fraction


def column_defects(word, twist):
    """Bit i records the vertical primal edge from row i to row i+1."""
    following = (word >> 1) | ((word & 1) << 3)
    return word ^ following ^ (twist << 3)


def occupation_histogram(width):
    """Count periodic spin lifts modulo complementation, in the twisted sector.

    The key (horizontal edge count, sorted vertical counts) keeps precisely the
    information needed to score the uniform mixture of the four wall positions.
    """
    if not isinstance(width, int) or width < 3:
        raise ValueError("the torus requires at least three columns")
    horizontal_bits = (4 * width).bit_length()
    row_bits = width.bit_length()
    row_mask = (1 << row_bits) - 1
    offsets = [horizontal_bits + i * row_bits for i in range(4)]
    vertical = [
        sum(((column_defects(x, 1) >> i) & 1) << shift for i, shift in enumerate(offsets))
        for x in range(16)
    ]
    increments = [[vertical[y] + (x ^ y).bit_count() for y in range(16)] for x in range(16)]
    packed_counts = Counter()
    for start in range(0, 16, 2):
        states = [{} for _ in range(16)]
        states[start][vertical[start]] = 1
        for _ in range(1, width):
            following = [defaultdict(int) for _ in range(16)]
            for x, counts in enumerate(states):
                for y, new_counts in enumerate(following):
                    increment = increments[x][y]
                    for code, multiplicity in counts.items():
                        new_counts[code + increment] += multiplicity
            states = following
        for end, counts in enumerate(states):
            seam = (end ^ start).bit_count()
            for code, multiplicity in counts.items():
                packed_counts[code + seam] += multiplicity

    histogram = Counter()
    for code, multiplicity in packed_counts.items():
        horizontal = code & ((1 << horizontal_bits) - 1)
        rows = tuple(sorted((code >> shift) & row_mask for shift in offsets))
        histogram[horizontal, rows] += multiplicity
    return histogram


def wall_moment(histogram, activity):
    """Return exact (Z_trivial, Z_twisted, reverse moment) for rational activity."""
    t = Fraction(activity)
    if t <= 0:
        raise ValueError("activity must be positive")
    total_words = sum(histogram.values())
    width = total_words.bit_length() // 4
    if width < 3 or total_words != 1 << (4 * width - 1):
        raise ValueError("expected a complete four-row occupation histogram")
    powers = [t ** j for j in range(8 * width + 1)]
    grouped = defaultdict(Fraction)
    for (horizontal, rows), count in histogram.items():
        grouped[rows] += count * powers[horizontal + sum(rows)]
    trivial = twisted = weighted_reciprocal = Fraction(0)
    for rows, mass in grouped.items():
        tilt = sum(1 / powers[2 * n] for n in rows)
        trivial += mass * tilt
        twisted += mass
        weighted_reciprocal += mass / tilt
    trivial *= powers[width] / 4
    moment = 4 * trivial * weighted_reciprocal / (powers[width] * twisted ** 2)
    return trivial, twisted, moment
