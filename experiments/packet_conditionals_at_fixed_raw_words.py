"""Finite exact controls for two packet charts at a fixed raw word."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

from check_passive_packet_sample import components
from interior_selector_marginal import (IDENTITY, W, bridge, equality_controls,
                                       mul, private, trace_chain, work_controls)
from passive_packet_perfect_sample import trace
from physical_cycle_wall_locations import packet


BITS = (0, 1)
CLOSED = [[W - 1] * 3 for _ in range(3)]
OPEN = [[[3 * int((i-j-d) % 3 == 0) for j in range(3)] for i in range(3)]
        for d in BITS]


def add(tables):
    tables = list(tables)
    return [[sum(t[i][j] for t in tables) for j in range(3)] for i in range(3)]


@lru_cache(maxsize=512)
def inside(controls, probe=False):
    table = IDENTITY
    for i, c in enumerate(controls):
        if i:
            table = mul(table, bridge(1))
        table = mul(table, private(c, probe))
    return table


def join(tables):
    value = tables[0]
    for following in tables[1:]:
        value = mul(mul(value, bridge(1)), following)
    return value


def gate(selector, a, b, c):
    return add(inside(packet(selector, bit, a, b or c)) for bit in BITS)


class ClampedFixture:
    """Three distinct selectors for one raw site and two padded source clauses."""

    def __init__(self, raw, negative_second):
        self.raw = raw
        self.negative_second = negative_second
        self.n = 3
        self.readers = [(0,), (1,), (2,), (0,), (1,), (2,),
                        (0, 1), (1, 2), (2, 0), (0,)]
        adjacency = [set() for _ in range(self.n + len(self.readers))]
        for j, sites in enumerate(self.readers):
            group = {*sites, self.n + j, self.n + (j-1) % len(self.readers)}
            for v in group:
                adjacency[v].update(group - {v})
        self.ports = tuple(map(frozenset, adjacency))

    @lru_cache(maxsize=8)
    def transfers(self, tau):
        x = self.raw
        lit = x ^ self.negative_second
        tabs = [inside((int(tau[0] or not x),)),
                gate(tau[1], x, x, x), gate(tau[2], lit, lit, lit)]
        tabs += [add(inside((int(t or not y),)) for y in BITS) for t in tau]
        eq = equality_controls(tau)
        tabs += [inside(tuple(eq[j:j+2])) for j in (0, 2, 4)]
        tabs.append(inside((tau[0],), True))
        return [[mul(tab, b) for b in (CLOSED, OPEN[int(j+1 == len(tabs))],
                                       bridge(1, int(j+1 == len(tabs))))]
                for j, tab in enumerate(tabs)]

    def mass(self, center, marks):
        tau = tuple(center ^ (v in marks) for v in range(self.n))
        tabs = self.transfers(tau)
        return trace_chain([options[int(self.n+j in marks)] for j, options in enumerate(tabs)])

    def all_openings(self, tau):
        accumulated = [IDENTITY]
        for closed, opened, _ in self.transfers(tau):
            accumulated = [mul(prefix, following) for prefix in accumulated
                           for following in (closed, opened)]
        return [trace(tab) for tab in accumulated]

    def literal_mass(self, tau):
        """Sum all private Boolean words with the microscopic inter-edge transfers."""
        value = 0
        for g in product(BITS, repeat=2):
            for y in product(BITS, repeat=3):
                controls = work_controls(tau, self.raw, g, y, self.negative_second)
                controls += tuple(equality_controls(tau))
                tabs = [mul(private(c), bridge(1)) for c in controls]
                tabs.append(mul(private(tau[0], True), bridge(1, 1)))
                value += trace_chain(tabs)
        return value


def verify_fixed_charts():
    rng = Random(4503)
    terms = atoms = factors = 0
    for x, negative in product(BITS, repeat=2):
        ring = ClampedFixture(x, negative)
        physical_total = 0
        chart_totals = [0, 0]
        for tau in product(BITS, repeat=3):
            exact = ring.literal_mass(tau)
            atoms += 32
            opened = ring.all_openings(tau)
            assert sum(opened) == exact == trace_chain([row[2] for row in ring.transfers(tau)])
            terms += len(opened)
            physical_total += exact
            for center in BITS:
                marks = frozenset(v for v, t in enumerate(tau) if center != t)
                if len(marks) <= 1:
                    chart_totals[center] += sum(opened)
        assert sum(chart_totals) == physical_total and all(chart_totals)
        for center in BITS:
            empty = ring.mass(center, frozenset())
            for _ in range(64):
                marks = frozenset(rng.sample(range(len(ring.ports)), rng.randrange(2, 7)))
                parts = components(ring.ports, marks)
                actual = Fraction(ring.mass(center, marks), empty)
                assert actual == prod(Fraction(ring.mass(center, p), empty) for p in parts)
                bounds = {v for v in marks if v >= ring.n}
                assert actual <= Fraction(ring.mass(center, marks-bounds), empty) * Fraction(3, W-1)**len(bounds)
                factors += len(parts) > 1
    assert factors > 0
    return atoms, terms, factors


def port_block():
    """An old mixed-sign triple, its three port pins and both copies of each equality."""
    rng = Random(541)
    comparisons = 0
    for central in product(BITS, repeat=3):
        selectors = tuple(rng.randrange(2) for _ in range(10))
        grouped = []
        for port in product(BITS, repeat=3):
            # Each incidence has a distinct pair of clause selectors. Print binary
            # implication (first or second) as (first or second or second).
            triples = [(port[0], 1-port[1], port[2])]
            for x, y in zip(central, port):
                triples.extend(((1-x, y, y), (x, 1-y, 1-y)))
            tables = [inside((int(selectors[i] or not port[i]),)) for i in range(3)]
            tables += [gate(t, a, b, c) for t, (a, b, c) in zip(selectors[3:], triples)]
            fixed = join(tables)
            # Independent transfer enumeration over all seven unintegrated gate bits.
            pins = tuple(int(selectors[i] or not port[i]) for i in range(3))
            prefixes = [inside(pins)]
            for t, (a, b, c) in zip(selectors[3:], triples):
                columns = [mul(bridge(1), inside(packet(t, g, a, b or c))) for g in BITS]
                prefixes = [mul(p, q) for p in prefixes for q in columns]
            assert fixed == add(prefixes)
            grouped.append((port, fixed))
        for width in range(4):
            for prefix in product(BITS, repeat=width):
                filtered = [tab for port, tab in grouped if port[:width] == prefix]
                assert len(filtered) == 2**(3-width)
                if width < 3:
                    children = [add(tab for port, tab in grouped if port[:width+1] == prefix+(b,))
                                for b in BITS]
                    assert add(filtered) == add(children)
                comparisons += 1
    return comparisons


if __name__ == "__main__":
    atoms, openings, factorizations = verify_fixed_charts()
    print(f"Two fixed-word charts: {atoms} private Boolean words, {openings} opened-boundary "
          f"terms, {factorizations} disconnected support factorizations.")
    print(f"Three free incidence ports: {port_block()} prefix masks, "
          "8192 private gate words checked by matrix summation.")
