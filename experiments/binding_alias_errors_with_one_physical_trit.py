"""Measure guard activation and simultaneous agreement on all inner wires of a split matching."""

from dataclasses import dataclass
from math import comb

from field_quotient_equivalence import pow_field
from pinned_gate_sign_cnf import PinnedGateCNF
from physical_gibbs_comparisons_on_signed_matching_sources import checksum
from rounding_partly_active_guarded_matchings import DefectBudget
from universal_masks_for_short_oracle_certificates import field_modulus


def code_dimensions(length, cap):
    """Lengths for the shortened binary BCH, greedy, and full-identity checks."""
    if type(length) is not int or type(cap) is not int or not 0 <= cap <= length:
        raise ValueError("expected a cap between zero and the number of discrepancies")
    if not cap:
        return (0, 0, 0)
    half = cap // 2
    forbidden = sum(comb(length - 1, j) for j in range(cap))
    return (half * length.bit_length() + cap % 2, forbidden.bit_length(), length)


def detection_columns(length, cap):
    """Build a binary linear check detecting every nonzero error of weight at most cap."""
    bch, greedy, identity = code_dimensions(length, cap)
    degree = length.bit_length()
    if cap == 0:
        return 0, (0,) * length
    if identity <= min(bch, greedy):
        return identity, tuple(1 << j for j in range(length))
    if bch <= greedy:
        columns = []
        modulus = field_modulus(degree) if cap >= 2 else None
        for locator in range(1, length + 1):
            value = cap % 2
            for h in range(cap // 2):
                power = pow_field(locator, 2 * h + 1, modulus)
                value |= power << (degree * h + cap % 2)
            columns.append(value)
        return bch, tuple(columns)
    # A previous subset of fewer than cap columns cannot sum to the next column.
    # Distances are clipped once they reach cap. Update from the pre-insertion table.
    costs = [0] + [cap] * ((1 << greedy) - 1)
    columns = []
    for _ in range(length):
        column = costs.index(cap)
        columns.append(column)
        costs = [min(cost, 1 + costs[syndrome ^ column]) for syndrome, cost in enumerate(costs)]
    return greedy, tuple(columns)


def error_syndrome_rows(error_rows, cap):
    """Express each detector bit directly as a parity of named split inputs."""
    count, columns = detection_columns(len(error_rows), cap)
    bits = [0] * count
    for column, row in zip(columns, error_rows, strict=True):
        while column:
            lowest = column & -column
            bits[lowest.bit_length() - 1] ^= row
            column ^= lowest
    return bits


@dataclass(frozen=True)
class TritQuery:
    variables: int
    rows: tuple
    signs: tuple

    def digit(self, word):
        return checksum(word, self.variables, self.rows, self.signs, 0)

    def on_extension(self, width):
        """Move the affine constant past newly appended named registers."""
        if width < self.variables:
            raise ValueError("the extension cannot discard original names")
        mask = (1 << self.variables) - 1
        rows = tuple((r & mask) | ((r >> self.variables) << width) for r in self.rows)
        return TritQuery(width, rows, self.signs)


def joint_zero_query(variables, bits, zeros=0):
    """Split simultaneous affine zero checks into two actual 0/1-valued ternary sums."""
    bits = tuple(bits)
    middle = len(bits) // 2
    rows, signs = [], []
    for block in (bits[:middle], bits[middle:]):
        if not block:
            continue
        parities = [0]
        for row in block:
            parities += [prior ^ row for prior in parities]
        rows.extend(p ^ zeros for p in parities[1:])
        # Each nonzero input has precisely 2^(b-1) odd dot products.
        signs.extend([1 if len(block) % 2 else 2] * (len(parities) - 1))
    return TritQuery(variables, tuple(rows), tuple(signs))


class GuardBinding:
    def __init__(self, decoder):
        self.decoder = decoder
        repairs = decoder.repairs
        split = repairs.split
        original_width = split.original.variables
        self.wire = tuple(sorted(port - original_width
                                 for j in decoder.wire_packets for port in repairs.logical[j]
                                 if port >= original_width))
        if len(set(self.wire)) != len(self.wire) or len(self.wire) != 2 * len(decoder.wire_packets):
            raise ArithmeticError("the two split repeated-site ports per inner wire were not found")
        wire = set(self.wire)
        self.order = self.wire + tuple(i for i in range(len(split.masters)) if i not in wire)
        self.error_rows = tuple((1 << split.masters[i]) | (1 << (original_width + i)) for i in self.wire)
        old_guard = decoder.parent.copies[decoder.parent.variables + 1][0]
        self.guard = repairs.printed.ports[old_guard - 1][0] - 1
        self.zeros = sum(1 << (p - 1) for p in repairs.printed.zeros)

    def raw_query(self, cap):
        """Read only original split bits, even when the cap is enforced on an extension."""
        if type(cap) is not int or not 0 <= cap <= len(self.order):
            raise ValueError("invalid total alias cap")
        width = self.decoder.repairs.split.source.variables
        bits = error_syndrome_rows(self.error_rows, min(cap, len(self.wire)))
        bits.append((1 << width) | (1 << self.guard))
        return joint_zero_query(width, bits, self.zeros)

    def prefix_budget(self, cap):
        return DefectBudget(self.decoder, cap, order=self.order)

    def prefix_query(self, budget):
        """Read the first already computed threshold at the end of the wire prefix."""
        if budget.decoder is not self.decoder or set(budget.order[:len(self.wire)]) != set(self.wire):
            raise ValueError("a budget counting this source's complete wire prefix is required")
        flag = budget.flags[len(self.wire) - 1][1][0]
        return self.flag_query(budget.variables, budget.cap, flag)

    def flag_query(self, variables, cap, flag):
        bits = [(1 << variables) | (1 << self.guard)]
        if cap:
            bits.append(1 << (flag - 1))
        return joint_zero_query(variables, bits, self.zeros)


class CompactBudget:
    """Count every discrepancy with a linear-size proper 3-CNF and expose the wire flag."""

    def __init__(self, binding, cap):
        if type(cap) is not int or not 0 <= cap <= len(binding.order):
            raise ValueError("invalid alias budget")
        self.binding, self.cap = binding, cap
        self.split = binding.decoder.repairs.split
        counter, flag = self._circuit(0)
        self.variables = len(counter.values) - 1
        self.clauses = self.split.source.clauses + tuple(counter.rows)
        self.query = binding.flag_query(self.variables, cap, flag)

    def _circuit(self, word):
        counter = PinnedGateCNF(self.split.source.variables, word, pin_inputs=False)
        zero = counter.pad
        def either(a, b):
            return counter.xor(counter.xor(a, b), counter.conjunction(a, b))

        def add(a, b, c):
            ab = counter.xor(a, b)
            carry = counter.xor(counter.conjunction(a, b), counter.conjunction(ab, c))
            return counter.xor(ab, c), carry

        errors = [counter.xor(master + 1, self.split.original.variables + j + 1)
                  for j, master in enumerate(self.split.masters)]
        flag = zero
        for j in self.binding.wire:
            flag = either(flag, errors[j])
        # A full adder replaces three input wires by two; leave at most two per column.
        columns = [errors]
        j = 0
        while j < len(columns):
            group = columns[j]
            carries = []
            while len(group) >= 3:
                digit, carry = add(group.pop(), group.pop(), group.pop())
                group.append(digit)
                carries.append(carry)
            if carries:
                columns.append(carries)
            j += 1
        carry = zero
        exceeds = zero
        for j, group in enumerate(columns):
            a = group[0]
            b = group[1] if len(group) == 2 else zero
            digit, carry = add(a, b, carry)
            exceeds = counter.conjunction(digit, exceeds) if self.cap >> j & 1 else either(digit, exceeds)
        if not (self.cap >> len(columns)) & 1:
            exceeds = either(carry, exceeds)
        else:
            exceeds = counter.conjunction(carry, exceeds)
        if exceeds != zero:
            counter.rows.append((-exceeds, zero, counter.second))
        return counter, flag

    def extension(self, word):
        counter, _ = self._circuit(word)
        return sum(b << i for i, b in enumerate(counter.values[1:]))


def guard_interval_basis(decoder):
    """Return an affine family of true split words above an all-zero satisfying assignment."""
    parent, repairs = decoder.parent, decoder.repairs
    if any(all(lit > 0 for lit in row) for row in parent.original):
        raise ValueError("the zero assignment must satisfy every original clause")
    n = parent.variables
    guard = n + 1
    copies = parent.copies[guard]
    helpers = decoder.wires[guard]
    locations = {frozenset(v + 1 for v, _ in packet): (packet, ports)
                 for packet, ports in zip(repairs.old.packets, repairs.logical, strict=True)}
    left = []
    for i in range(n):
        packet, ports = locations[frozenset((copies[i], copies[i+1], helpers[i]))]
        left.append(next(port for (site, _), port in zip(packet, ports, strict=True)
                         if site + 1 == copies[i]))
    base = repairs.graph.old_word(decoder.encode(0))
    basis = []
    delta = 0
    for i in reversed(range(n - 1)):
        companion, = parent.copies[guard + 2 + i]
        delta ^= (1 << (copies[i+1] - 1)) | (1 << (companion - 1))
        moved = repairs.split.equal_extension(repairs.printed.lift(delta))
        # Use the right-hand raw value on BOTH local endpoints; the singleton helper stays zero.
        basis.append(moved ^ (1 << left[i]) ^ (1 << left[n-1]))
    return base, tuple(reversed(basis))
