"""One public candidate, stable failed rows, and distances on subdivided Hall boards."""

from forced_hall_bits_of_satisfiable_reversible_orbit_boards import MirroredClockBoard
from succinct_reversible_orbits_in_a_fixed_matching_proof import QuantifiedClock


class SubdividedCandidateBoard:
    def __init__(self, original, *, padding_factor=32768, extra=None):
        self.original = original
        self.s, self.t = self.original.s, self.original.t
        self.padding = padding_factor*self.original.side if extra is None else extra
        if self.padding < 1:
            raise ValueError("A nonempty subdivision is required")
        self.side = self.original.side+self.padding

    def successor(self, v):
        old = self.original.side
        if not 0 <= v < self.side:
            raise ValueError("Row outside the received board")
        if v == 0:
            return old
        if v == self.side-1:
            return self.original.successor(0)
        if v >= old:
            return v+1
        return self.original.successor(v)

    def neighbors(self, i):
        base = self.t if i == self.s else i
        return base, self.successor(base)

    def candidate_prefix(self, i):
        """Number of selected graph vertices at indices strictly below i."""
        n = self.side
        left = min(i, n)
        right = min(max(i-n, 0), n)
        return int(self.s < left)+int(self.t < left)+right-int(self.t < right)


class DistanceBoard(SubdividedCandidateBoard):
    def __init__(self, prefix, clauses, *, spare_pair=False, padding_factor=32768, extra=None):
        source = QuantifiedClock(prefix, clauses)

        def forward(tick):
            # Both signs take the same identity step out of each original clean state.
            return source.gate(tick-1) if tick else None

        original = MirroredClockBoard(source.width, source.width, forward, spare_pair=spare_pair)
        super().__init__(original, padding_factor=padding_factor, extra=extra)


def gate_occurrences(a, b, compare):
    z, x, y, t = a & b, a & (1-b), (1-a) & b, int(a == b)
    # Logical variables in the original printed row order; signs preserve Hamming differences.
    values = (a, z, x, b, z, y, x, y, t)
    return (*values, a | b, z, t) if compare else values


def disagreement(u, v, compare):
    return sum(x != y for x, y in zip(gate_occurrences(*u, compare),
                                       gate_occurrences(*v, compare)))


PAIR = {(a, b, c, d, comp): disagreement((a, b), (c, d), comp)
        for a in range(2) for b in range(2) for c in range(2) for d in range(2)
        for comp in (False, True)}


def distance_by_prefixes(u, v):
    """Exact full lifted distance for two graph selections of the host target cardinality."""
    if len(u) != len(v) or sum(u) != sum(v):
        raise ValueError("Selections must have equal length and cardinality")
    if 2*sum(u) != len(u):
        raise ValueError("The half-clique lift requires the target cardinality")
    seen = [0]*4
    first = second = weight = 0
    for i, (new1, new2) in enumerate(zip(u, v)):
        for key, count in enumerate(seen):
            a, c = divmod(key, 2)
            weight += count*PAIR[a, new1, c, new2, False]
        seen[2*new1+new2] += 1
        # At comparator j, a is the old sorted bit at j-1. The carry from the
        # right is the new bit OR the old sorted bit at j.
        breaks = sorted({1, i+1, *(max(1, min(i+1, p+k))
                                  for p in (first, second) for k in (0, 1))})
        for j, after in zip(breaks, breaks[1:]):
            a, b = int(j <= first), int(new1 or j < first)
            c, d = int(j <= second), int(new2 or j < second)
            weight += (after-j)*PAIR[a, b, c, d, True]
        first += new1
        second += new2
    return 180*weight


def candidate_selection(board):
    return bytearray(board.candidate_prefix(i+1)-board.candidate_prefix(i)
                     for i in range(2*board.side+2))
