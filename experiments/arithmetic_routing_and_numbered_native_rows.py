"""Arithmetic seam colors and indexed signed rows for the side-thirteen robust lift."""

from bisect import bisect_left
from collections import defaultdict
from functools import cache
from math import gcd, isqrt

from boolean_gates_in_four_lift_matchings import EVEN
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, clause_gate_blocks


# Two horizontal shear cycles followed by two vertical shear cycles.
PALETTES = ((3, 5, 11), (7, 9, 10), (0, 2, 4), (6, 8, 13))
CORNERS = tuple(tuple(c for c in range(8) if c.bit_count() % 2 != bit) for bit in (0, 1))


@cache
def cycle_parameters(period, step):
    divisor = gcd(period, step)
    length = period // divisor
    return divisor, length, pow(step // divisor, -1, length)


def incident_ports(side, site):
    """Yield every distinct physical neighbor and the port used at both ends."""
    x, y = divmod(site, side)
    for axis, (position, fixed) in enumerate(((x, y), (y, x))):
        period = side // 2 if axis == 1 and side % 2 == 0 else side
        for extra in (0, 1):
            step = (2 * fixed + extra) % side
            if not step or (extra and (step + 2 * fixed) % side == 0):
                continue
            palette = PALETTES[2 * axis + extra]
            matched = (2 * step) % side == 0
            if not matched:
                divisor, length, inverse = cycle_parameters(period, step)
            for direction in ((1,) if matched else (1, -1)):
                other = (position + direction * step) % side
                color = 0
                if not matched:
                    tail = position if direction == 1 else other
                    index = ((tail % period) // divisor * inverse) % length
                    color = 2 if length % 2 and index == length - 1 else index % 2
                neighbor = other * side + fixed if axis == 0 else fixed * side + other
                yield neighbor, palette[color]


def arithmetic_links(side):
    for site in range(side * side):
        for neighbor, port in incident_ports(side, site):
            if site < neighbor:
                yield site, neighbor, port


def compile_formula(clauses):
    """Use the registered literal lift with arithmetic routing on every wire."""
    clauses = tuple(tuple(c) for c in clauses)
    routings = {w: arithmetic_links for block in clause_gate_blocks(clauses)
                for x, y, z, _ in block for w in (x, y, z)}
    return RobustMatchingLift(clauses, 13, reference_links=arithmetic_links, wire_routings=routings)


def clean_cells(module, side, row):
    a, skip = divmod(row, side - 1)
    b = skip + int(skip >= a)
    return ((module, 0, a), (module, 1, b), (module, 2, (2 * b - a) % side))


class IndexedNativePrint:
    """Reference implementation of the rank and lookup formulas for the numbered printer."""

    def __init__(self, clauses, decorated):
        clauses = tuple(tuple(c) for c in clauses)
        if not clauses or any(len(c) != 3 or any(type(v) is not int or not v for v in c)
                              or len({abs(v) for v in c}) != 3 for c in clauses):
            raise ValueError("expected a nonempty proper signed ternary formula")
        self.decorated = bool(decorated)
        self.invert = []
        paths = defaultdict(list)
        fresh = max(abs(v) for c in clauses for v in c) + 1
        for c in clauses:
            positive = [v for v in c if v > 0]
            false_wire = {v: fresh + i for i, v in enumerate(positive)}
            conjunction = fresh + len(positive)
            neg = [false_wire[v] if v > 0 else -v for v in c]
            gates = [(v, v, false_wire[v], 1) for v in positive]
            gates.extend(((neg[0], neg[1], conjunction, 0), (conjunction, neg[2], 0, 0)))
            for x, y, z, invert in gates:
                start = 6 * len(self.invert)
                self.invert.append(invert)
                for j, label in enumerate((0, x, 0, y, z, z)):
                    paths[label].append(start + j)
            fresh = conjunction + 1

        self.gate_modules = 6 * len(self.invert)
        self.hub_count = 0
        self.replacement = {}
        for path in paths.values():
            side = 1 + isqrt(len(path) - 1)
            first_hub = 15 * self.gate_modules + 39 * self.hub_count
            for a, b, port in arithmetic_links(side):
                shore, coordinate = divmod(port, 6)
                base = first_hub + 13 * shore + coordinate
                self.replacement[base + 39 * b] = base + 39 * a
            for j, module in enumerate(path):
                passive = (module % 6 // 2 + 1) % 3
                self.replacement[15 * module + 5 * passive + 4] = first_hub + 39*j + 13*passive + 12
            self.hub_count += side * side
        self.removed = sorted(self.replacement)
        self.fibers = 15 * self.gate_modules + 39 * self.hub_count - len(self.removed)
        self.groups = 124 * len(self.invert) + 156 * self.hub_count
        self.block_size = 25 if self.decorated else 19
        self.rows = self.groups * 16 * self.block_size
        self.anchor = 2 * self.fibers + 1
        self.sites = self.anchor + self.groups * 16 * (13 if self.decorated else 10)

    def fiber(self, module, shore, coordinate):
        if module < self.gate_modules:
            cell = 15 * module + 5 * shore + coordinate
        else:
            cell = 15 * self.gate_modules + 39 * (module - self.gate_modules) + 13 * shore + coordinate
        name = self.replacement.get(cell, cell)
        return name - bisect_left(self.removed, name)

    def group(self, index):
        if not 0 <= index < self.groups:
            raise IndexError("base group outside the print")
        gate, r = divmod(index, 124)
        rhs = 0
        if gate >= len(self.invert):
            hub, r = divmod(index - 124 * len(self.invert), 156)
            cells = clean_cells(self.gate_modules + hub, 13, r)
        elif r < 120:
            module, r = divmod(r, 20)
            cells = clean_cells(6 * gate + module, 5, r)
        else:
            i, j = divmod(r - 120, 2)
            start = 6 * gate
            cells = ((start + i, 0, j), (start + 2 + j, 1, i), (start + 4 + (i ^ j), 2, i))
            rhs = 1 if (i or j) else (32 ^ (0x69 if self.invert[gate] else 0))
        return tuple(self.fiber(*cell) for cell in cells), rhs

    def ordinary_clause(self, index):
        group, slot = divmod(index, 16)
        (a, b, c), rhs = self.group(group)
        t = EVEN[slot // 4]
        corner = CORNERS[(rhs >> t) & 1][slot % 4]
        return tuple((1 + 2 * f + ((t >> j) & 1)) * (-1 if corner >> j & 1 else 1)
                     for j, f in enumerate((a, b, c)))

    def row(self, index):
        if not 0 <= index < self.rows:
            raise IndexError("microscopic row outside the print")
        block, r = divmod(index, self.block_size)
        width = 4 if self.decorated else 3
        private = self.anchor + block * (3 * width + 1)
        junction, local = divmod(r, 5 + 2 * self.decorated)
        if junction == 3:
            pad = private + 3 * width + 1
            sign = -1 if local % 2 else 1
            return sign * self.anchor, sign * (private + 2 * width + 1), -pad if local >= 2 else pad
        literal = self.ordinary_clause(block)[junction]
        vertex = self.anchor if not junction else private + (junction - 1) * width + 1
        target = private + junction * width + 1
        right = target + 1
        if local < 4:
            sign = -1 if local % 2 else 1
            return sign * vertex, -sign * target, literal if local < 2 else right
        if local == 4:
            return literal, right, target + 2
        sign = 1 if local == 5 else -1
        return sign * vertex, sign * target, sign * (target + 3)
