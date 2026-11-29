"""Proper ternary lookup rows sharing the two halves of a binary address."""

from dataclasses import dataclass
from itertools import product
from operator import and_, or_, xor

from transversal_violations_as_ternary_source_loss import gate_clauses


@dataclass(frozen=True)
class LookupRow:
    left: int
    right: int
    matches: tuple
    addresses: tuple

    def print(self, read):
        pattern = sum(read(address) << i for i, address in enumerate(self.addresses))
        return -self.left, -self.right, self.matches[pattern]


class LookupChart:
    def __init__(self, named):
        self.named = named
        self.last = named
        self.rows = []
        self.operations = []
        self.one, self.active, self.pad, self.other_pad = [self.fresh() for _ in range(4)]
        for flag in (self.one, self.active):
            for a, b in product((1, -1), repeat=2):
                self.rows.append((flag, a * self.pad, b * self.other_pad))

    def fresh(self):
        self.last += 1
        return self.last

    def copy(self, source):
        result = self.fresh()
        for sign in (1, -1):
            self.rows.extend(((-source, result, sign * self.pad), (source, -result, sign * self.pad)))
        self.operations.append((result, source, source, and_))
        return result

    def gate(self, op, a, b):
        variable = next((abs(x) for x in (a, b) if abs(x) != self.one), self.one)
        if abs(a) == abs(b) or self.one in (abs(a), abs(b)):
            def value(literal, bit):
                return (1 if abs(literal) == self.one else bit) ^ (literal < 0)
            low, high = [op(value(a, z), value(b, z)) for z in (0, 1)]
            if low == high:
                return self.one if low else -self.one
            return variable if high else -variable
        result = self.fresh()
        self.rows.extend(gate_clauses(a, b, result, op))
        self.operations.append((result, a, b, op))
        return result

    def divide(self, digits, divisor):
        """Return little-endian quotient and remainder wires for a known divisor."""
        width = (divisor - 1).bit_length()
        if divisor & (divisor - 1) == 0:
            return digits[width:], digits[:width]
        remainder = [-self.one] * width
        quotient = []
        for bit in reversed(digits):
            shifted = [bit, *remainder]
            borrow = -self.one
            difference = []
            for i, wire in enumerate(shifted):
                value = self.gate(xor, wire, borrow)
                if divisor >> i & 1:
                    difference.append(-value)
                    borrow = self.gate(or_, -wire, borrow)
                else:
                    difference.append(value)
                    borrow = self.gate(and_, -wire, borrow)
            success = -borrow
            quotient.append(success)
            remainder = [self.gate(xor, a, self.gate(and_, success, self.gate(xor, a, b)))
                         for a, b in zip(shifted[:width], difference)]
        groups = ((1 << len(digits)) + divisor - 1) // divisor
        return list(reversed(quotient))[:(groups - 1).bit_length()], remainder

    def prefixes(self, digits, root):
        values = [root]
        for bit in reversed(digits):
            values = [self.gate(and_, parent, sign * bit)
                      for parent in values for sign in (-1, 1)]
        return values

    def add_lookup(self, digits, expected, group_size, coordinate):
        size = 1 << len(digits)
        if not 1 <= group_size <= size:
            raise ValueError("the group size must lie between one and the alphabet size")
        quotient, remainder = self.divide(list(digits), group_size)
        split = len(quotient) // 2
        left = self.prefixes(quotient[:split], self.copy(self.active))
        right = self.prefixes(quotient[split:], self.copy(self.active))
        indicators = self.prefixes(remainder, self.one)
        predicates = [-self.one]
        for pattern in range(1, 1 << group_size):
            low = pattern & -pattern
            predicates.append(self.gate(or_, predicates[pattern ^ low], indicators[low.bit_length() - 1]))
        matches = tuple(-self.gate(xor, expected, pred) for pred in predicates)
        for group, start in enumerate(range(0, size, group_size)):
            sites = tuple((coordinate, z) for z in range(start, min(start + group_size, size)))
            self.rows.append(LookupRow(left[group % len(left)], right[group // len(left)], matches, sites))

    def require_when_active(self, literal):
        self.rows.extend(((-self.active, literal, self.pad), (-self.active, literal, -self.pad)))

    def print(self, read):
        return [row.print(read) if isinstance(row, LookupRow) else row for row in self.rows]

    def section(self, name, enabled):
        if not 0 <= name < 1 << self.named:
            raise ValueError("named word out of range")
        word = name | (1 << (self.one - 1)) | (int(enabled) << (self.active - 1))
        for output, a, b, op in self.operations:
            left = (word >> (abs(a) - 1) & 1) ^ (a < 0)
            right = (word >> (abs(b) - 1) & 1) ^ (b < 0)
            word |= op(left, right) << (output - 1)
        return word
