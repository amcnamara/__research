"""Witness and exact full samplers for even sign rotations of public parity cells."""

from fractions import Fraction
from itertools import product
from math import lcm, prod
from random import SystemRandom

from odd_bases_on_signed_source_clauses import join_cells
from perfect_fano_winding import exact_choice
from winding_at_signed_five_row_junctions import BITS, COLD, complete_source_word, thermal_table


ROTATIONS = (0, 3, 5, 6)


def center_syndrome(scopes, right):
    """Translate a nearest codeword to zero, preserving distance to the parity image."""
    n = max(v for row in scopes for v in row)
    masks = [sum(1 << (v - 1) for v in row) for row in scopes]
    def residual(word):
        return right ^ sum(((word & a).bit_count() % 2) << i for i, a in enumerate(masks))
    return min((residual(x) for x in range(1 << n)), key=lambda value: (value.bit_count(), value))


def oriented_cell(scopes, right, rotation):
    if rotation not in ROTATIONS:
        raise ValueError("the orientation must flip an even number of parts")
    rows = []
    for i, scope in enumerate(scopes):
        corner = (1 | (((right >> i) & 1) << 1)) ^ rotation
        rows.append(tuple(-v if corner >> j & 1 else v for j, v in enumerate(scope)))
    return tuple(rows)


def source_from_sign_reads(scopes, cells, reads, query_negative, rng):
    """Read one designated A sign in each selected cell. Sample every unread orientation."""
    if not 0 <= reads <= cells:
        raise ValueError("invalid cell read budget")
    n = max(v for row in scopes for v in row)
    result = {}
    parts = [set(column) for column in zip(*scopes)]
    for i in range(cells):
        if i < reads:
            # Every first literal has the same sign, so one answer satisfies the whole cell.
            part_values = 1 - int(query_negative(i, 0, 0))
        else:
            part_values = rng.choice(ROTATIONS)
        for j, sites in enumerate(parts):
            for v in sites:
                result[i*n + v] = (part_values >> j) & 1
    result.update({n*cells + j + 1: 1 for j in range(cells-1)})
    return result


def rows_from_two_reads(scopes, right, cells, query_negative):
    rows = []
    for i in range(cells):
        a = 1 ^ int(query_negative(i, 0, 0))
        c = int(query_negative(i, 0, 2))
        rotation = a | ((a ^ c) << 1) | (c << 2)
        rows.append(oriented_cell(scopes, right, rotation))
    return rows


class NativeCellChain:
    """Contract exact source weights through a single named port of each cell."""
    def __init__(self, cells, port, decorated=False, t=COLD):
        if not cells:
            raise ValueError("at least one source cell is required")
        self.cells = tuple(tuple(cell) for cell in cells)
        self.port = port
        self.decorated, self.t = decorated, Fraction(t)
        self.rows = join_cells(self.cells, port)
        table = thermal_table(decorated, self.t)
        self.denominator = lcm(*(weight.denominator for weight in table))
        self.h = tuple(int(weight * self.denominator) for weight in table)
        self.bridge = {(u, v): sum(self.h[1-u+v+z] for z in BITS) for u, v in product(BITS, repeat=2)}
        self.locals, self.forward, self.sites = [], [], []
        for cell in self.cells:
            sites = sorted({abs(v) for row in cell for v in row})
            self.sites.append(sites)
            if sites != list(range(1, 1+max(sites))):
                raise ValueError("number cell sites consecutively from one")
            masses = [{}, {}]
            for word in range(1 << len(sites)):
                truth_counts = (sum(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in row) for row in cell)
                masses[(word >> (port-1)) & 1][word] = prod(self.h[j] for j in truth_counts)
            self.locals.append(masses)
            totals = [sum(m.values()) for m in masses]
            if self.forward:
                previous = self.forward[-1]
                totals = [totals[v] * sum(previous[u] * self.bridge[u, v] for u in BITS) for v in BITS]
            self.forward.append(totals)

    def partition(self):
        s = len(self.rows)
        return Fraction((1 << (s+1)) * sum(self.forward[-1]), self.denominator**s)

    def sample(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        ports = [exact_choice(BITS, self.forward[-1], rng)]
        for weights in reversed(self.forward[:-1]):
            v = ports[-1]
            ports.append(exact_choice(BITS, [weights[u]*self.bridge[u, v] for u in BITS], rng))
        ports.reverse()
        source = {}
        offset = 0
        for v, sites, tables in zip(ports, self.sites, self.locals):
            table = tables[v]
            word = exact_choice(tuple(table), table.values(), rng)
            source.update({offset+j: (word >> (j-1)) & 1 for j in sites})
            offset += len(sites)
        for i, (u, v) in enumerate(zip(ports, ports[1:]), 1):
            source[offset+i] = exact_choice(BITS, [self.h[1-u+v+z] for z in BITS], rng)
        return complete_source_word(self.rows, self.decorated, self.t, source, rng)
