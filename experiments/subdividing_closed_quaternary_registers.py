"""Subdivide shared registers of a recognized closed cyclic-addition print."""

from dataclasses import dataclass
from operator import index as integer_index

from recovering_quaternary_addition_from_signed_packets import (
    DIGITS, PERMUTATIONS, PacketTable, opposite, signed_packet,
)


NEGATIVE = tuple(-d % 4 for d in DIGITS)


def read_digit(word, pair):
    lo, hi = pair
    return ((word >> (lo-1)) & 1) + 2*((word >> (hi-1)) & 1)


def write_digit(pair, value):
    lo, hi = pair
    return ((value & 1) << (lo-1)) | ((value >> 1) << (hi-1))


@dataclass
class _Cell:
    old_pair: tuple
    right: tuple
    internal: tuple
    frame: tuple
    packets: list


class SubdividedRegisters:
    """Retain all original named bits, including their unique helpers and padding.

    Each shared edge becomes length+1 crossed connections between components.
    One four-packet two-port component copies the incoming digit at each step.
    """

    def __init__(self, law, length):
        if type(length) is not int or length < 1:
            raise ValueError("expected a positive subdivision length")
        self.law = law
        self.length = length
        self.names = law.names
        self.cells = []
        new_rows = []
        replacement = [{} for _ in law.tables]

        def new_pair():
            self.names += 2
            return self.names-1, self.names

        for edge in law.graph.edges:
            (u, j), (v, k) = law.graph.uses[edge]
            previous = opposite(law.tables[u].frames[j])
            final = opposite(law.tables[v].frames[k])
            old_pair = law.registers[edge]
            left = old_pair
            for step in range(length):
                excluded = {previous, final} if step+1 == length else {previous}
                choices = [f for f in PERMUTATIONS if opposite(f) not in excluded]
                frame = choices[(edge+step) % len(choices)]
                previous = opposite(frame)
                right = new_pair()
                internal = tuple(new_pair() for _ in range(5))
                e02, e03, e12, e13, e23 = internal
                # Four Kirchhoff equations on K4 without its 0--1 edge.
                # External terms in their sum are F(left) and -F(right).
                local = (
                    ((left, e02, e03), (frame, DIGITS, NEGATIVE)),
                    ((right, e12, e13), (tuple(-x % 4 for x in frame), DIGITS, NEGATIVE)),
                    ((e02, e12, e23), (DIGITS, DIGITS, DIGITS)),
                    ((e03, e13, e23), (DIGITS, DIGITS, NEGATIVE)),
                )
                packets = []
                for regs, frames in local:
                    (ports, part), self.names = signed_packet(regs, (0, 1, 2), frames, self.names)
                    packets.append(PacketTable(regs, ports, part))
                    new_rows.extend(part)
                self.cells.append(_Cell(old_pair, right, internal, frame, packets))
                left = right
            replacement[v].update(zip(old_pair, left))
        for p, names in zip(law.tables, replacement, strict=True):
            for row in p.rows:
                new_rows.append(tuple((1 if x > 0 else -1)*names.get(abs(x), abs(x)) for x in row))
        self.rows = tuple(new_rows)
        self.fiber_size = 1 << (4*len(self.cells))

    def project(self, word):
        """Restrict a new named word to the old named coordinates."""
        return integer_index(word) & ((1 << self.law.names)-1)

    def extend(self, word, index):
        """Unrank the fiber over a satisfying original word, including all private bits."""
        word, index = integer_index(word), integer_index(index)
        if not 0 <= word < 1 << self.law.names:
            raise ValueError("original word is outside its named bit range")
        if any(not any(((word >> (abs(x)-1)) & 1) == (x > 0) for x in row)
               for row in self.law.rows):
            raise ValueError("a satisfying original word is required")
        if not 0 <= index < self.fiber_size:
            raise IndexError("subdivision fiber index out of range")
        for cell in self.cells:
            d = read_digit(word, cell.old_pair)
            f = cell.frame[d]
            a, b = index & 3, (index >> 2) & 3
            index >>= 4
            c, e, h = (-f-a) % 4, (f-b) % 4, (a+b) % 4
            word |= write_digit(cell.right, d)
            for pair, digit in zip(cell.internal, (a, c, b, e, h), strict=True):
                word |= write_digit(pair, digit)
            local_words = ((d, a, c), (d, b, e), (a, b, h), (c, e, h))
            for table, digits in zip(cell.packets, local_words, strict=True):
                word |= table.lift(digits)
        return word
