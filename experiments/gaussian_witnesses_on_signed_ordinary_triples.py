"""Finite-bit local hyperplanes on signed ordinary clauses and their two physical prints."""

from collections import defaultdict, deque
from fractions import Fraction
from functools import cache
from math import isqrt
from random import SystemRandom

from recovering_signed_five_row_paths import recover_printed_junctions
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def loss(rows, word):
    return sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in rows)


def shell_ratio(radius):
    """Adjacent shell product divided by mass for the positive parabolic profile."""
    g = [j * (radius + 1 - j) for j in range(radius + 2)]
    return Fraction(sum(a*b for a, b in zip(g, g[1:])), sum(a*a for a in g))


def acceptance_floor(odd, bits, tail):
    """A B-bit lower approximation to exp(-x*x/2), x=odd/2^(B+1)."""
    exponent = bits + 4 * (tail.bit_length() - 1) + 2
    precision = bits + exponent + 4
    # Downward fixed-point rounding of 1-x*x/(2*2^exponent).
    divisor = 1 << (bits - 1)
    value = (1 << precision) - (odd*odd + divisor - 1) // divisor
    for _ in range(exponent):
        value = (value * value) >> precision
    return value >> (precision - bits)


def normal_midpoint(rng, bits):
    """Return the signed grid numerator of one bounded-time approximate normal."""
    tail = 1 << isqrt(2 * (bits + 3)).bit_length()
    span_bits = bits + tail.bit_length()
    for _ in range(8 * tail * (bits + 2)):
        odd = 2 * rng.getrandbits(span_bits) + 1 - (1 << span_bits)
        ticket = rng.getrandbits(bits)
        # exp(-u) <= 2^(-floor(u)). Skip distant rejected cells exactly.
        floor_u = (odd*odd) >> (2*bits + 3)
        if floor_u >= bits:
            continue
        if ticket < (1 << (bits - floor_u)) and ticket < acceptance_floor(odd, bits, tail):
            return odd
    return 0


class SignedShellFilter:
    """Share signed real sites and aggregate private regular-tree branches by depth."""

    def __init__(self, rows, degree=None, radius=None):
        self.rows = tuple(tuple(row) for row in rows)
        if not self.rows or any(len(row) != 3 or not all(row) or len(set(map(abs, row))) != 3
                                for row in self.rows):
            raise ValueError("expected nonempty proper signed triples")
        incidence = defaultdict(list)
        for row in self.rows:
            for lit in row:
                incidence[abs(lit)].append((lit, row))
        actual = max(map(len, incidence.values()))
        self.degree = max(3, actual) if degree is None else degree
        if self.degree < max(3, actual):
            raise ValueError("padding degree must cover all real occurrences and be at least three")
        self.radius = (1 if self.degree <= 25 else 64) if radius is None else radius
        if self.radius < 1:
            raise ValueError("radius must be positive")
        self.names = sorted(incidence)
        self.deficit = {v: self.degree-len(incidence[v]) for v in self.names}
        self.neighbors = {}
        for v in self.names:
            self.neighbors[v] = [(abs(w), 1 if (lit > 0) == (w > 0) else -1)
                                 for lit, row in incidence[v] for w in row if abs(w) != v]
        self.paths = {v: self._paths(v) for v in self.names}
        self.distances = {v: set() for v in self.names}
        for paths in self.paths.values():
            for other, (distance, _) in paths.items():
                self.distances[other].add(distance)
        self.seed_count = len(self.names) + self.radius * sum(bool(d) for d in self.deficit.values())
        self.bits = 48 + 2 * self.seed_count.bit_length()

    def _paths(self, root):
        paths = {root: (0, 1)}
        queue = deque([root])
        while queue:
            v = queue.popleft()
            distance, sign = paths[v]
            if distance == self.radius:
                continue
            for other, edge in self.neighbors[v]:
                if other not in paths:
                    paths[other] = (distance+1, sign*edge)
                    queue.append(other)
        return paths

    def coefficients(self, site):
        """Expand one compressed row for direct covariance or local probability checks."""
        result = {}
        for owner, (distance, sign) in self.paths[site].items():
            for depth, value in enumerate(self._weights(owner, distance)):
                if value:
                    result[owner, depth] = sign * value
        return result

    def _weights(self, owner, distance):
        return weights(self.degree, self.radius, self.deficit[owner], distance)

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        responses = {}
        for owner in self.names:
            count = self.radius + 1 if self.deficit[owner] else 1
            noise = [normal_midpoint(rng, self.bits) for _ in range(count)]
            for dist in self.distances[owner]:
                responses[owner, dist] = sum(a*z for a, z in zip(self._weights(owner, dist), noise))
        raw = {}
        for v, paths in self.paths.items():
            field = sum(sign*responses[u, dist] for u, (dist, sign) in paths.items())
            raw[v] = int(field < 0)
        other = {v: 1-b for v, b in raw.items()}
        return min((raw, other), key=lambda w: loss(self.rows, w))

    def passing(self, rng=None, attempts=8192):
        """Return a verified old word, or None when the stated trial budget is exhausted."""
        for _ in range(attempts):
            word = self.draw(rng)
            if 32*loss(self.rows, word) < 3*len(self.rows):
                return word
        return None


@cache
def weights(degree, radius, deficit, distance):
    """Common integer scale. Real site at depth zero, private spheres at positive depths."""
    branch = 2*(degree-1)
    values = []
    for depth in range(1 + (radius-distance if deficit else 0)):
        j = distance + depth
        multiplicity = 1 if depth == 0 else 2*deficit * branch**(depth-1)
        if radius == 1:
            amplitude = (8, -1)[j]
        elif j == 0:
            amplitude = 0
        else:
            amplitude = (-1)**j * j * (radius+1-j)
            multiplicity *= branch**(radius-j)
        values.append(amplitude * isqrt(multiplicity << 80))
    return tuple(values)


@cache
def _private_truths(decorated):
    """Use the ordinary printer's zero anchor and unmodified canonical completion."""
    stride = 13 if decorated else 10
    words = [lift_word(((1,2,3),),truth,decorated,0,False) for truth in range(8)]
    return tuple(tuple((word >> (4+j)) & 1 for j in range(stride)) for word in words)


def lift_named_word(rows, raw, decorated):
    """Emit an ordinary private path per row without shifting a whole-file integer."""
    if (isinstance(rows,(tuple,list)) and rows and raw
            and max(raw)==max(abs(a) for row in rows for a in row)
            and all(b in (0,1) for b in raw.values())):
        table = _private_truths(bool(decorated))
        result = raw.copy()
        cursor = max(raw)+1
        result[cursor] = 0
        for row in rows:
            truth = sum((int(raw[abs(a)]) ^ (a < 0)) << j for j,a in enumerate(row))
            for bit in table[truth]:
                cursor += 1
                result[cursor] = bit
        return result
    return _packed_lift_named_word(rows, raw, decorated)


def _packed_lift_named_word(rows, raw, decorated):
    """Original implementation, retained for the legacy offset convention on unused names."""
    names = sorted(raw)
    index = {v: i for i, v in enumerate(names, 1)}
    dense = [tuple(index[abs(a)] * (1 if a > 0 else -1) for a in row) for row in rows]
    packed = sum(raw[v] << (i-1) for v, i in index.items())
    full = lift_word(dense, packed, decorated, 0, False)
    result = raw.copy()
    first_private = max(names) + 1
    for offset in range(1 + (13 if decorated else 10)*len(rows)):
        result[first_private+offset] = (full >> (len(names)+offset)) & 1
    return result


def passing_printed_word(printed, rng=None, attempts=8192):
    """Read a shuffled, switched physical print and test the actual emitted assignment."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    word = SignedShellFilter(source).passing(rng, attempts)
    if word is None:
        return None
    full = lift_named_word(source, word, decorated)
    result = {abs(name): full[v] ^ (name < 0) for v, name in mapping.items()}
    if loss(printed, result) != loss(source, word):
        raise ArithmeticError("printed assignment failed its exact source-loss identity")
    return result
