"""Gather hidden native rows on bounded-degree routes and return a named word."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction


@dataclass
class RoutedWord:
    word: dict
    anchor: int
    maximum_row_distance: int
    largest_edge_load: int
    packet_hops: int
    one_way_rounds: int


def route_named_word(printed, solver, *, anchor=None):
    """Simulate distinct O(log n)-bit messages per port, given poly(n)-sized IDs."""
    rows = tuple(tuple(row) for row in printed)
    incidence = defaultdict(list)
    for index, row in enumerate(rows, start=1):
        if len(row) != 3 or 0 in row or len(set(map(abs, row))) != 3:
            raise ValueError("expected proper native triples")
        for name in map(abs, row):
            incidence[name].append(-index)
    if anchor is None:
        candidates = [v for v, neighbors in incidence.items()
                      if len(neighbors) > max(12, len(rows) // 4)]
        if len(candidates) != 1:
            raise ValueError("supply the anchor on a small or ambiguous print")
        anchor, = candidates
    if anchor not in incidence:
        raise ValueError("unknown anchor")

    def neighbors(v):
        if v > 0:
            return incidence[v]
        return (u for u in map(abs, rows[-v - 1]) if u == anchor or len(incidence[u]) <= 12)

    parent = {anchor: None}
    distance = {anchor: 0}
    frontier = deque([anchor])
    while frontier:
        v = frontier.popleft()
        for u in neighbors(v):
            if u not in parent:
                parent[u] = v
                distance[u] = distance[v] + 1
                frontier.append(u)
    if any(-j not in parent for j in range(1, len(rows) + 1)):
        raise ValueError("a native row could not reach the anchor")

    # Packets contain their own row address and signed literals.
    queues = defaultdict(list)
    for j, row in enumerate(rows, start=1):
        queues[-j].append((j, row))
    by_depth = defaultdict(list)
    for v, level in distance.items():
        if level:
            by_depth[level].append(v)
    row_depth = max(distance[-j] for j in range(1, len(rows) + 1))
    loads = Counter()
    rounds = 0
    for level in range(row_depth, 0, -1):
        for v in by_depth[level]:
            loads[v] = len(queues[v])
            queues[parent[v]].extend(queues[v])
        rounds += max((loads[v] for v in by_depth[level]), default=0)
    packets = sorted(queues[anchor])
    if [j for j, _ in packets] != list(range(1, len(rows) + 1)):
        raise ArithmeticError("row reports did not arrive exactly once")
    answer = solver(tuple(row for _, row in packets))
    sent = {j: tuple(answer[abs(lit)] for lit in row) for j, row in packets}
    if any(bit not in (0, 1) for values in sent.values() for bit in values):
        raise ValueError("solver returned a non-Boolean name")

    # Reverse every recorded path, then forward the three bits on the original
    # row incidences, including the high-degree names omitted from the tree.
    replies = {anchor: sent}
    for level in range(1, row_depth + 1):
        for v in by_depth[level]:
            replies[v] = {j: replies[parent[v]][j] for j, _ in queues[v]}
    result = {}
    for j, row in enumerate(rows, start=1):
        for name, bit in zip(map(abs, row), replies[-j][j]):
            if name in result and result[name] != bit:
                raise ArithmeticError("returned bits disagree at a shared site")
            result[name] = bit
    return RoutedWord(result, anchor, row_depth, max(loads.values()), sum(loads.values()), rounds)


@dataclass(frozen=True)
class RotationGroup:
    """One angle is pi times numerator / 2**denominator_exponent."""
    first_name: int
    size: int
    digit_bits: int
    numerator: int

    @property
    def denominator_exponent(self):
        return self.digit_bits * (self.size - 1)

    def phase_in_pi_units(self, name):
        """Return the actual local phase, reduced modulo two, exactly."""
        j = name - self.first_name
        if not 0 <= j < self.size:
            raise ValueError("name outside this rotation group")
        shift = self.denominator_exponent - j * self.digit_bits
        return Fraction(self.numerator % (2 << shift), 1 << shift)


def program_rotations(word, controls, *, digit_bits=8):
    """Program fixed power-of-two frequencies indexed by dense received names."""
    n = len(word)
    if not n or set(word) != set(range(1, n + 1)) or any(b not in (0, 1) for b in word.values()):
        raise ValueError("expected a nonempty dense vector of named bits")
    if type(controls) is not int or not 1 <= controls <= n:
        raise ValueError("expected a positive number of controls at most the number of sites")
    if type(digit_bits) is not int or digit_bits < 2:
        raise ValueError("each radix digit needs at least two binary places")
    quotient, remainder = divmod(n, controls)
    first = 1
    groups = []
    for i in range(controls):
        size = quotient + (i < remainder)
        numerator = 0
        for v in range(first, first + size):
            numerator = (numerator << digit_bits) + word[v]
        groups.append(RotationGroup(first, size, digit_bits, numerator))
        first += size
    return groups
