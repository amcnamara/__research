"""Modular input encoding and local row lookup for the original compact physical printer."""

from bisect import bisect_right
from collections import Counter
from itertools import product
from math import isqrt

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint
from signed_pair_summaries_on_affine_sat import clauses_for


def polynomial_remainder(coefficients, modulus, p):
    """Divide by a monic polynomial. Coefficients start at degree zero."""
    result = list(coefficients)
    degree = len(modulus) - 1
    for top in range(len(result) - 1, degree - 1, -1):
        factor = result[top]
        for j, value in enumerate(modulus):
            result[top - degree + j] = (result[top - degree + j] - factor * value) % p
    return tuple(result[:degree])


def extension_tables(p, n, *, packed=False):
    if type(n) is not int or n < 1 or type(p) is not int or p < 2 or any(
            p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("a positive input length and prime modulus are required")
    degree = 1
    while p ** degree < 2 * ((n + degree - 1) // degree if packed else n):
        degree += 1
    divisors = [v + (1,) for d in range(1, degree // 2 + 1)
                for v in product(range(p), repeat=d)]
    elements = list(product(range(p), repeat=degree))
    modulus = next(v + (1,) for v in elements
                   if all(any(polynomial_remainder(v + (1,), divisor, p))
                          for divisor in divisors))
    return elements, modulus


def evaluation_powers(point, terms, modulus, p):
    degree = len(point)
    power = (1,) + (0,) * (degree - 1)
    for _ in range(terms):
        yield power
        coefficients = [0] * (2 * degree - 1)
        for i, x in enumerate(power):
            for j, y in enumerate(point):
                coefficients[i + j] += x * y
        power = tuple(v % p for v in polynomial_remainder(coefficients, modulus, p))


def modular_code_forms(p, n):
    """The scalar forms at all evaluation points and all inner linear functionals."""
    elements, modulus = extension_tables(p, n)
    for point in elements:
        powers = list(evaluation_powers(point, n, modulus, p))
        for functional in elements:
            yield tuple(sum(a * b for a, b in zip(value, functional)) % p
                        for value in powers)


def translated_pivot(table, shift, coordinates):
    """Fold f(i XOR shift) into a signed one-based table name."""
    count = 1 << coordinates
    if not 0 <= shift < count or not 0 <= table < 1 << count:
        raise ValueError("truth table or translation exceeds the alphabet")
    moved = sum(((table >> (i ^ shift)) & 1) << i for i in range(count))
    complement = ((1 << count) - 1) ^ moved
    return 1 + moved if moved < complement else -(1 + complement)


def marker_alternatives(marker, left, right):
    """Both ordered pairs can always be satisfied by setting left to one."""
    return (((-marker, left, right), (marker, left, right)),
            ((marker, left, right), (-marker, left, right)))


def xor_packet(repetitions):
    """Return the two equal-inventory parity choices on three public sites."""
    base = tuple(clauses_for(((1, 2, 3),), 0)) * repetitions
    return base, tuple((-a, b, c) for a, b, c in base)


def connected_header(sites):
    names = sorted(set(sites))
    if not names or names[0] <= 0:
        raise ValueError("positive old variable names are required")
    return tuple((v, names[-1] + 1, names[-1] + 2) for v in names)


def gate_count(rows):
    return sum(2 + sum(literal > 0 for literal in row) for row in rows)


class BalancedPacketPrint:
    """Look up a row using only the local packet's choice and public tables."""

    def __init__(self, header, packets, decorated):
        self.header = tuple(header)
        self.packets = tuple(tuple(tuple(rows) for rows in choices) for choices in packets)
        old_names = {abs(literal) for row in self.header for literal in row}
        if not old_names or not self.packets:
            raise ValueError("a header and at least one packet are required")
        self.gate_starts = [gate_count(self.header)]
        for choices in self.packets:
            if not choices or not choices[0]:
                raise ValueError("every packet needs a nonempty first alternative")
            baseline = Counter(v for row in choices[0] for v in row)
            if any(abs(v) not in old_names for v in baseline):
                raise ValueError("the header must introduce every old name")
            for rows in choices:
                if any(len(row) != 3 or len({abs(v) for v in row}) != 3 for row in rows):
                    raise ValueError("every alternative must contain proper triples")
                if Counter(v for row in rows for v in row) != baseline:
                    raise ValueError("signed multiplicities must agree within each packet")
            self.gate_starts.append(self.gate_starts[-1] + gate_count(choices[0]))
        self.decorated = decorated
        zeros = [0] * len(self.packets)
        self.baseline = IndexedNativePrint(self.source(zeros), decorated)
        self.tables = {}
        for i, choices in enumerate(self.packets):
            for option in range(1, len(choices)):
                selected = zeros.copy()
                selected[i] = option
                self.tables[i, option] = IndexedNativePrint(self.source(selected), decorated)

    def source(self, choices):
        body = (row for packet, choice in zip(self.packets, choices, strict=True)
                for row in packet[choice])
        return self.header + tuple(body)

    def row(self, read_choice, index):
        gate = index // (124 * 16 * self.baseline.block_size)
        packet = bisect_right(self.gate_starts, gate) - 1
        if 0 <= packet < len(self.packets):
            option = read_choice(packet)
            if not 0 <= option < len(self.packets[packet]):
                raise ValueError("packet choice outside its public table")
            if option:
                return self.tables[packet, option].row(index)
        return self.baseline.row(index)

    def marker_row(self, packet):
        """Third field of this row is positive exactly for marker option one."""
        neg, left, right = self.packets[packet][0][0]
        if (neg >= 0 or min(left, right) <= 0 or
                self.packets[packet] != marker_alternatives(-neg, left, right)):
            raise ValueError("the requested packet is not an input marker")
        gate = self.gate_starts[packet] + 2
        return (124 * gate + 120) * 16 * self.baseline.block_size
