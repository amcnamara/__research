"""Exact two-name coin with a late exhaustive branch.

Starting solely from the recovered service triples and calibrated tap,
certify an affine half with A models and at most log2(A) determining bits
on the other half. The hard part need not have polynomial enumeration delay.
"""
from collections import Counter, defaultdict
from itertools import product

import networkx as nx

from reading_the_guarded_split_twice_at_the_numbered_prism_marker import (
    InnerSplit, exact_pair, propagate,
)


def binary_parts(names, rows):
    """Partition exact-one binary rows into the two colors of each component."""
    g = nx.Graph()
    g.add_nodes_from(names)
    g.add_edges_from(row for row in rows if len(row) == 2)
    if not nx.is_bipartite(g):
        return None
    colors = nx.bipartite.color(g)
    return [(frozenset(x for x in group if not colors[x]),
             frozenset(x for x in group if colors[x]))
            for group in nx.connected_components(g)]


def determines(names, rows, seeds):
    """A verified pin must propagate to a complete assignment or a conflict.

    A known binary component has two possible orientations. In each, all
    neighbors of its true vertices are determined. Close using the row sums.
    Accept only vertices determined in BOTH orientations. Iterate to closure.
    """
    parts = binary_parts(names, rows)
    if parts is None:
        return False
    incident = defaultdict(list)
    for row in rows:
        assert len(row) in (2, 3) and len(set(row)) == len(row)
        for x in row:
            incident[x].append(row)

    def close(known, newly):
        known = set(known)
        queue = set(newly)-known
        known.update(queue)
        while queue:
            x = queue.pop()
            for row in incident[x]:
                todo = set(row)-known
                if len(todo) == 1:
                    y = todo.pop()
                    known.add(y)
                    queue.add(y)
        return known

    relevant = []
    for left, right in parts:
        if not left or not right:
            continue
        directions = [{v for x in side for row in incident[x] for v in row}
                      for side in (left, right)]
        relevant.append((next(iter(left)), *directions))
    known = close((), seeds)
    while known != names:
        before = len(known)
        for v, left, right in relevant:
            if v in known and not (left <= known or right <= known):
                known = close(known, close(known, left) & close(known, right))
        if len(known) == before:
            return False
    return True


class LatePair:
    """Caller supplies a calibrated ReceivedJoin. The switch is not supplied."""

    def __init__(self, rec):
        self.rec = rec
        self.g = g = InnerSplit(rec.triples, rec.marker, rec.inverted)
        cold = g.propagate(0)
        if (cold is None or cold[1] or set(cold[0]) != g.names
                or {x for x, b in cold[0].items() if b} != g.default):
            raise ValueError('default not certified')
        alt = g.propagate(1)
        if alt is None:
            raise ValueError('empty alternative already decided')
        pins, self.rows = alt
        self.names = g.names - set(pins)
        degree = Counter(x for row in self.rows for x in row)
        binary = {x for row in self.rows if len(row) == 2 for x in row}
        # Try every live coordinate and both orientations. High degree first
        # only affects recognition time within the polynomial bound.
        for x in sorted(self.names, key=lambda x: (-degree[x], x)):
            for bit in (1, 0):
                branch = propagate(self.rows, {x: bit})
                if not branch:
                    continue
                taken, rows = branch
                if any(len(r) != 2 for r in rows):
                    continue
                parts = binary_parts(self.names - set(taken), rows)
                if parts is None:
                    continue
                probes = [min((a | b) & binary or (a | b)) for a, b in parts]
                if not determines(self.names, self.rows, [x, *probes]):
                    continue
                self.switch, self.easy = x, bit
                self.probes = tuple(probes)
                self.mass = 1 << len(probes)
                return
        raise ValueError('no certified split with a large free half')

    def accepts(self, side, values):
        pins = dict(zip(self.probes, values, strict=True))
        pins[self.switch] = side
        test = propagate(self.rows, pins)
        if test is None:
            return False
        known, rows = test
        if rows or set(known) != self.names:
            raise ArithmeticError('undetermined root')
        return True

    def hard_count(self):
        return sum(self.accepts(1-self.easy, values) for values in
                   product((0, 1), repeat=len(self.probes)))

    def floor_coin(self, rng):
        if rng.randrange(self.mass+1):
            return 1
        extra = self.hard_count()
        return int(rng.randrange(self.mass+1+extra) < extra)

    def rejection(self, rng):
        """Faster control. Uniformly propose default, easy or hard codes."""
        while True:
            z = rng.randrange(1+2*self.mass)
            if z == 0:
                return 0
            if z <= self.mass or self.accepts(
                    1-self.easy, ((z-self.mass-1) >> i & 1 for i in range(len(self.probes)))):
                return 1

    def draw(self, rng, *, exhaustive=False):
        return exact_pair(self.floor_coin if exhaustive else self.rejection, self.rec, rng)


def threshold_coin(words, cap, rng):
    """Optimal next-item inspections when only the length cap is known.

    Return one with probability W/(1+W) for any list length W <= cap.
    A single uniform number in [0,1) is compared with the ascending sequence
    j/(1+j). First remove the interval above cap/(cap+1).
    """
    if cap < 0:
        raise ValueError('a nonnegative cap is required')
    # An interval narrower than the minimum breakpoint separation contains
    # at most one unresolved threshold. A modular comparison then suffices.
    size = 1 << (2*(cap+1).bit_length())
    lo = rng.getrandbits(size.bit_length()-1)
    exception = {}

    def below(j):
        remainder = size*j - lo*(j+1)
        if remainder <= 0:
            return False
        if remainder >= j+1:
            return True
        if j in exception:
            return exception[j]
        assert not exception
        while True:
            digit, remainder = divmod(2*remainder, j+1)
            fresh = rng.getrandbits(1)
            if digit != fresh or remainder == 0:
                exception[j] = fresh < digit
                return exception[j]

    if not below(cap):
        return 0
    for j, _ in enumerate(words, 1):
        if below(j):
            return 1
    return 0
