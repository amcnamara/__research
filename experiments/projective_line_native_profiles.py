"""Recognize signed parity quartets on all lines of a binary projective space."""

from itertools import combinations

from parity_scores_at_five_row_junctions import SourcePackets
from sampling_separable_native_loss import active_bits


class ProjectiveLines:
    def __init__(self, dimension):
        if dimension < 2:
            raise ValueError("expected projective lines on at least three points")
        self.order = 1 << dimension
        self.points = self.order - 1
        self.lines = tuple((a, b, a ^ b) for a in range(1, self.order)
                           for b in range(a + 1, self.order) if b < (a ^ b))
        self.index = {line: i for i, line in enumerate(self.lines)}
        stars = [0] * self.order
        for i, line in enumerate(self.lines):
            for point in line:
                stars[point] |= 1 << i
        self.stars = tuple(stars)
        self.linear = tuple(sum(((a & g).bit_count() % 2) << (a - 1)
                                for a in range(1, self.order)) for g in range(self.order))

    def line_index(self, a, b):
        return self.index[tuple(sorted((a, b, a ^ b)))]

    def syndrome(self, point_word):
        if type(point_word) is not int or not 0 <= point_word < 1 << self.points:
            raise ValueError("point word outside the named projective space")
        value = 0
        for i in active_bits(point_word):
            value ^= self.stars[i + 1]
        return value

    def nearest(self, word):
        """Index of a closest additive function, breaking ties in coordinate order."""
        return min(range(self.order), key=lambda g: (word ^ self.linear[g]).bit_count())

    def raw_rows(self, signs=0):
        if not 0 <= signs < 1 << len(self.lines):
            raise ValueError("a sign is required for each line")
        return tuple(tuple(-site if corner >> j & 1 else site for j, site in enumerate(line))
                     for i, line in enumerate(self.lines) for corner in range(8)
                     if (corner.bit_count() + (signs >> i & 1)) % 2)


def recognize_quartets(clauses):
    """Return canonical coordinates, point-to-printed names and the true input sign word."""
    packets = SourcePackets.recognize(clauses)
    names = packets.names
    order = len(names) + 1
    if packets.ordinary or order < 4 or order & (order - 1):
        raise ValueError("expected a complete projective-line parity print")
    if 6 * len(packets.equations) != (order - 1) * (order - 2):
        raise ValueError("incorrect number of line quartets")
    table = {}
    signed = []
    for mask, sign in packets.equations:
        line = tuple(names[i] for i in active_bits(mask))
        signed.append((line, sign))
        for a, b in combinations(line, 2):
            key = tuple(sorted((a, b)))
            if key in table:
                raise ValueError("two lines contain the same pair")
            table[key] = next(c for c in line if c != a and c != b)
    points = [0]
    seen = {0}
    for generator in names:
        if generator in seen:
            continue
        added = [generator if not x else table[tuple(sorted((x, generator)))] for x in points]
        if len(set(added)) != len(added) or seen.intersection(added):
            raise ValueError("the incidence table does not give binary addition")
        points.extend(added)
        seen.update(added)
    if len(points) != order:
        raise ValueError("the incidence table does not give binary addition")
    coordinates = {v: j for j, v in enumerate(points)}
    geometry = ProjectiveLines(order.bit_length() - 1)
    signs = 0
    for line, sign in signed:
        a, b, c = (coordinates[v] for v in line)
        if a ^ b != c:
            raise ValueError("a printed triple violates the recovered binary addition")
        signs |= sign << geometry.line_index(a, b)
    return geometry, tuple(points), signs
