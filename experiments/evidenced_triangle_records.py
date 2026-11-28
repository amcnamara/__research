"""Exact triangle records and original words under named private unary evidence."""

from fractions import Fraction as F
from math import inf

from evidenced_private_cycle import EvidencedPrivateCycle
from frustrated_record_buffer_floors import FrustratedBufferFloors
from separated_frustrated_triangle_records import TriangleRecordLaw


def _record_distances(positions, length, resets):
    """Position distances along arcs with no fixed shared private state."""
    if not resets:
        def distance(a, b):
            return min(abs(a-b), length-abs(a-b))
    else:
        # Transfer a uses h_a,h_{a+1}. A pin at h_a separates transfer a-1
        # from a, including the seam. Unwrap each remaining run separately.
        start = min(resets)
        run = offset = 0
        coordinates = [None] * length
        for k in range(length):
            a = (start+k) % length
            if a in resets:
                run, offset = a, 0
            coordinates[a] = (run, offset)
            offset += 1

        def distance(a, b):
            left, right = coordinates[a], coordinates[b]
            return abs(left[1]-right[1]) if left[0] == right[0] else inf

    return [[min(distance(a, b) for a in left for b in right)
             for right in positions] for left in positions]


class EvidencedTriangleRecords(FrustratedBufferFloors, TriangleRecordLaw):
    """Condition or reweight private states and helpers on the original clause cycle.

    The evidence dictionaries map printed variable names to their two rational
    weights. A zero fixes the corresponding variable to the other value.
    Constructor-fixed records stay fixed on every marginal, draw and count.
    record_mass and complete_records operate on an explicit full record vector.
    """

    def __init__(self, law, state_fields=None, helper_fields=None, *, fixed_records=None):
        self._load_geometry(law)
        self.fixed_records = {}
        self.fixed_records = self._pins(fixed_records)
        self.all_frustrated = frozenset(self.frustrated)
        self.frustrated.difference_update(self.fixed_records)
        self.private = EvidencedPrivateCycle(law, state_fields, helper_fields)
        self.tables = self.private.tables
        self.scalar = self.model.scalar
        length = len(self.tables)
        allowed = [tuple(h for h, w in enumerate(self.private.state_fields.get(name, (1, 1))) if w)
                   for name in self.private.variables]
        for i, (without, with_difference) in enumerate(self.tables):
            j = (i+1) % length
            for h in allowed[i]:
                for k in allowed[j]:
                    entry = 2*h+k
                    if not 0 < with_difference[entry] <= without[entry]:
                        raise ValueError("the private evidence fails positivity or difference domination on its support")
            if i not in self.private.resets and j not in self.private.resets:
                for weights in (without, with_difference):
                    odds = F(weights[0]*weights[3], weights[1]*weights[2])
                    if not F(1, 2) <= odds <= 2:
                        raise ValueError("an unpinned private transfer exceeds the contraction odds")
        distances = _record_distances(self.positions, length, self.private.resets)
        free_distances = [[inf if i != j and (i in self.fixed_records or j in self.fixed_records)
                           else d for j, d in enumerate(row)] for i, row in enumerate(distances)]
        self._build_maps(free_distances)
        # Keep the physical distances inspectable, even for fixed records.
        self.distances = distances

    def _pins(self, extra):
        pins = dict(self.fixed_records)
        for i, value in (extra or {}).items():
            if (not isinstance(i, int) or i not in range(self.size)
                    or not isinstance(value, int) or value not in range(4)):
                raise ValueError("invalid pinned triangle record")
            if i in pins and pins[i] != value:
                raise ValueError("conflicting triangle record pins")
            pins[i] = value
        return pins

    def conditional(self, i, values):
        known = self._pins(values)
        if i in self.fixed_records:
            return tuple(F(x == known[i]) for x in range(4))
        return super().conditional(i, known)

    def common_floor(self, i, r, known):
        return super().common_floor(i, r, self._pins(known))

    def radius_weights(self, i, values, pins=None):
        pins = self._pins(pins)
        if i in self.fixed_records:
            yield 0, self.conditional(i, pins)
        else:
            yield from super().radius_weights(i, values, pins)

    def draw_records(self, rng=None, pins=None):
        return super().draw_records(rng, self._pins(pins))

    def marginal_lower(self, site, pins, limit):
        return super().marginal_lower(site, self._pins(pins), limit)

    def partition_interval(self, relative_error, pins=None):
        return super().partition_interval(relative_error, self._pins(pins))

    def _complete(self, word, rng):
        return self.private.complete(word, rng)
