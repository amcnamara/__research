"""A homogeneous five-lane clock and uniformly addressable redundant Hall fields."""

from functools import lru_cache
from itertools import permutations
from math import comb

from succinct_reversible_orbits_in_a_fixed_matching_proof import matrix_value


ID = tuple(range(5))
TARGET = (4, 0, 1, 2, 3)  # On true, lane one goes to zero.


def then(first, second):
    return tuple(second[i] for i in first)


def inverse(p):
    return tuple(p.index(i) for i in range(5))


def five_cycle(p):
    i = p[0]
    visited = 1
    while i:
        i = p[i]
        visited += 1
    return visited == 5


@lru_cache(maxsize=1)
def commutator_table():
    cycles = [p for p in permutations(range(5)) if five_cycle(p)]
    pairs = {}
    for a in cycles:
        for b in cycles:
            word = then(then(then(a, b), inverse(a)), inverse(b))
            if five_cycle(word):
                pairs.setdefault(word, (a, b))
    assert set(pairs) == set(cycles) and len(pairs) == 24
    return pairs


class FiveLaneBoard:
    """Depth-d quantified input with fixed lane count and a direct tick lookup."""

    def __init__(self, prefix, clauses):
        if (any(q not in "AE" for q in prefix)
                or any(not 1 <= abs(x) <= len(prefix) for row in clauses for x in row)):
            raise ValueError("Invalid prenex formula")
        self.prefix = prefix
        self.clauses = clauses
        self.length = (4**(len(prefix)+1)-1)//3
        self.period = 4*self.length-2
        self.side = 5*self.period
        self.mark_count = self.period//2
        self.s, self.t = 0, 1

    def forward_gate(self, j):
        if not 0 <= j < self.length:
            raise ValueError("Invalid forward clock")
        length = self.length
        target = TARGET
        negative = False
        assignment = 0
        invert_output = False
        for k in range(len(self.prefix)):
            q = self.prefix[k]
            child = (length-1)//4
            final_inverse = (q == "E") ^ negative
            if j == 4*child:
                gate = target if final_inverse else ID
                return inverse(gate) if invert_output else gate
            segment, j = divmod(j, child)
            a, b = commutator_table()[inverse(target) if final_inverse else target]
            target = a if segment in (0, 2) else b
            if segment >= 2:
                j = child-1-j
                invert_output = not invert_output
            negative = q == "E"
            assignment |= (segment in (1, 3)) << k
            length = child
        gate = target if matrix_value(self.clauses, assignment) ^ negative else ID
        return inverse(gate) if invert_output else gate

    def gate(self, j):
        if not 0 <= j < self.period:
            raise ValueError("Tick outside the five-lane clock")
        if j < self.length:
            return self.forward_gate(j)
        if j < self.period-self.length:
            return ID
        return inverse(self.forward_gate(self.period-1-j))

    def successor(self, v):
        j, lane = divmod(v, 5)
        return 5*((j+1) % self.period)+self.gate(j)[lane]

    def neighbors(self, row):
        v = self.t if row == self.s else row
        return v, self.successor(v)

    def marked_row(self, index):
        if not 0 <= index < self.mark_count:
            raise ValueError("Marker outside middle clock interval")
        return 5*(self.length+index)


class SubdividedBoard:
    """Replace the known forced row's successor edge by a path through n fresh names."""

    def __init__(self, original):
        if original.s == 0 or original.t == 0:
            raise ValueError("The forced probe must be an unmodified row")
        self.original = original
        self.s, self.t = original.s, original.t
        self.side = 2*original.side
        self.mark_count = original.side

    def successor(self, v):
        n = self.original.side
        if v == 0:
            return n
        if v == 2*n-1:
            return self.original.successor(0)
        if v >= n:
            return v+1
        return self.original.successor(v)

    def neighbors(self, row):
        v = self.t if row == self.s else row
        return v, self.successor(v)

    def marked_row(self, index):
        if not 0 <= index < self.mark_count:
            raise ValueError("Marker outside subdivision")
        return self.original.side+index


def word_size(side):
    return 10083*comb(2*side+2, 2)+1440


def marker_size(board):
    return 36*board.mark_count*(2*board.side+1)


def marked_field(board, index):
    if not 0 <= index < marker_size(board):
        raise ValueError("Marker rank outside the original word")
    total_vertices = 2*board.side+2
    incidence, local = divmod(index, 36)
    which, other = divmod(incidence, total_vertices-1)
    v = board.marked_row(which)
    if other >= v:
        other += 1
    a, b = sorted((v, other))
    edge = a*(2*total_vertices-a-1)//2+b-a-1
    # Six copies, three occurrences of each of the two opposite ring positions.
    copy, occurrence = divmod(local, 6)
    complement, displacement = divmod(occurrence, 3)
    position = 4 if complement else 1
    window = (position-displacement) % 6
    gate_row = int(v == b)
    site = 324*edge+108*gate_row+18*copy+3*window+1+displacement
    return site, complement


def sample_field(board, randbits, *, attempts=None):
    """Uniform conditional on success; unlimited attempts give exact expected-time sampling."""
    count = marker_size(board)
    used = 0
    while attempts is None or used < attempts:
        used += 1
        index = randbits((count-1).bit_length())
        if index < count:
            return marked_field(board, index)
    return None
