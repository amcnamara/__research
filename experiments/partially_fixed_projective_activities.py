"""Mask-blind pin prediction and distance amplification on the fixed odd-incidence permanent hosts."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import ceil, prod

from average_and_pointwise_projective_support import (
    DirectionBudgetExceeded, affine_core_count, flow_source, matching_residue, permanent_host,
    printed_edge_support, registered_moduli, signed_padded_cores,
)
from counting_witnesses_from_prime_field_scores import integer_from_residues
from cyclic_quotient_descent import divide, mul
from input_pivots_for_projective_witness_tensors import signed_padding_factor
from pinned_gate_sign_cnf import zero_pad_rows
from relative_quotient_padding import irreducible
from semantic_walsh_rank import parity
from typical_projective_scores_of_three_cnf import bounded_occurrence_core


def predict_from_coordinate_pins(rows, weights, prime):
    """Use all observed coordinate pins and exactly contract the exterior. No mask is supplied."""
    rows = tuple(rows)
    for order, core in signed_padded_cores(rows, weights.keys()):
        pins = []
        for name in order:
            a, b = weights[name]
            if a % prime == b % prime == 0:
                raise ValueError("a projective point must be nonzero")
            if a % prime == 0 or b % prime == 0:
                pins.append((name, int(a % prime == 0)))
        try:
            count, _, _ = affine_core_count(core, order, 0, pins)
        except DirectionBudgetExceeded:
            continue
        if not count:
            return False
        _, outer = signed_padding_factor(rows, order, weights, prime)
        return bool(outer)
    raise ValueError("no recognized signed affine core")


def affine_partial_live(rows, order, points, prime, subset):
    """Test an entire partial contraction by grouping equal exterior fibers of the affine solution."""
    index = {v: i for i, v in enumerate(order)}
    tests = [(sum(1 << index[abs(v)] for v in row), sum(1 << index[-v] for v in row if v < 0))
             for row in rows]
    inside = [sum((a >> j & 1) << i for j, i in enumerate(subset)) for a in range(1 << len(subset))]
    mask = sum(1 << i for i in subset)
    remaining = set(inside)
    while remaining:
        a = next(iter(remaining))
        pins = [(order[i], a >> i & 1) for i in subset]
        _, word, _ = affine_core_count(rows, order, 0, pins)
        if word is None:
            remaining.remove(a)
            continue
        outside = word & ~mask
        group = {b for b in remaining if all((outside | b) & scope != bad for scope, bad in tests)}
        total = sum(prod(points[i][b >> i & 1] for i in subset) for b in group)
        if total % prime:
            return True
        remaining -= group
    return False


def predict_from_small_restrictions(rows, weights, prime, budget):
    """Search all fixed-size zero certificates without being told which entries were prescribed."""
    if budget < 0:
        raise ValueError("expected a nonnegative mask size bound")
    rows = tuple(rows)
    for order, core in signed_padded_cores(rows, weights.keys()):
        try:
            count, _, _ = affine_core_count(core, order, 0)
        except DirectionBudgetExceeded:
            continue
        if not count:
            return False
        _, outer = signed_padding_factor(rows, order, weights, prime)
        if not outer:
            return False
        points = [weights[v] for v in order]
        return all(affine_partial_live(core, order, points, prime, subset)
                   for subset in combinations(range(len(order)), min(budget, len(order))))
    raise ValueError("no recognized signed affine core")


def evaluation_masks(dimension, field_bits):
    """All nonzero binary linear forms on the evaluations of a binary-coefficient polynomial."""
    size = 1 << field_bits
    modulus = irreducible(field_bits)
    counts = Counter()
    for a in range(size):
        powers = [1]
        for _ in range(1, dimension):
            powers.append(divide(mul(a, powers[-1]), modulus)[1])
        for b in range(1, size):
            mask = sum(parity(b & power) << i for i, power in enumerate(powers))
            if mask:
                counts[mask] += 1
    return counts


def code_masks(dimension, eta):
    required = 2+ceil(dimension/eta)
    bits = (required-1).bit_length()
    length = (1 << bits)*((1 << bits)-1)
    if (1 << dimension)-1 <= length:
        return Counter({mask: 1 for mask in range(1, 1 << dimension)})
    return evaluation_masks(dimension, bits)


def equality_ring(start, length, output):
    """A cyclic implication chain and two bridges identify every site with the output."""
    if length < 5:
        raise ValueError("five sites leave distinct attachment positions")
    for j in range(length):
        x, y, h = (start+(j+i) % length for i in range(3))
        yield -x, y, h
        yield -x, y, -h
    a, b, h, t = range(start, start+4)
    yield -output, a, h
    yield -output, a, -h
    yield -b, output, t
    yield -b, output, -t


class ProtectedFlowFamily:
    """The core for one permanent dimension. Stretch all output rings to obtain further primes."""

    def __init__(self, side, tolerance):
        self.side = side
        tolerance = Fraction(tolerance)
        if side < 2 or not 0 < tolerance < Fraction(1, 2):
            raise ValueError("expected matrix side at least two and a tolerance between zero and one half")
        eta = tolerance/2
        vertices, edges = permanent_host(side)
        self.vertices, self.edge_count = vertices, len(edges)
        rows, sites = flow_source(vertices, edges, [1]*vertices)
        message = [i*side+j+1 for i in range(side-1) for j in range(side-1)]
        self.multiplicities = code_masks(len(message), eta)
        self.stride = sum(self.multiplicities.values())
        zeros = tuple(range(sites+1, sites+4))
        sites += 3
        rows.extend(zero_pad_rows(zeros))
        self.gates, self.outputs = [], {}
        for mask in sorted(self.multiplicities):
            args = [v for j, v in enumerate(message) if mask >> j & 1]
            if len(args) == 1:
                args.append(zeros[0])
            left = args[0]
            for right in args[1:]:
                sites += 1
                gate = (left, right, sites)
                self.gates.append(gate)
                for bad in (1, 2, 4, 7):
                    rows.append(tuple(-v if bad >> i & 1 else v for i, v in enumerate(gate)))
                left = sites
            self.outputs[mask] = left
        self.source = rows
        self.source_sites = sites
        self.base, self.base_size, self.join = bounded_occurrence_core(rows, sites)
        uses = defaultdict(list)
        for i, v in enumerate((v for row in rows for v in row), 1):
            uses[abs(v)].append(i)
        self.edge_copies = [uses[e][0] for e in range(1, self.edge_count+1)]
        # The first copy can be a connector. The second copy of a gate output has degree three.
        self.attachments = {mask: uses[root][1] for mask, root in self.outputs.items()}
        self.used_names = set(uses)
        self.repeat = max(5, ceil(self.base_size/(eta*self.stride)))

    def print_core(self, extra=0):
        if extra < 0:
            raise ValueError("a ring extension must be nonnegative")
        rows, size = list(self.base), self.base_size
        for mask, physical in self.attachments.items():
            length = (self.repeat+extra)*self.multiplicities[mask]
            rows.extend(equality_ring(size+1, length, physical))
            size += length
        return rows, size, self.join, self.edge_copies

    def lift(self, edge_word, extra=0):
        """Lift an edge word through the actual circuit, occurrence copies, zero pads and rings."""
        values = edge_word
        for a, b, v in self.gates:
            values |= (((values >> (a-1)) ^ (values >> (b-1))) & 1) << (v-1)
        names = [abs(v) for row in self.source for v in row]
        names.extend(v for v in range(1, self.source_sites+1) if v not in self.used_names)
        word = sum(1 << i for i, v in enumerate(names) if values >> (v-1) & 1)
        position = self.base_size
        for mask, v in self.outputs.items():
            length = (self.repeat+extra)*self.multiplicities[mask]
            if values >> (v-1) & 1:
                word |= ((1 << length)-1) << position
            position += length
        return word


def permanent_from_protected_bits(matrix, tolerance, oracle):
    side = len(matrix)
    if any(len(row) != side or any(value not in (0, 1) for value in row) for row in matrix):
        raise ValueError("expected a square zero-one permanent instance")
    if side < 2:
        return matrix[0][0] if side else 1
    family = ProtectedFlowFamily(side, tolerance)
    initial_size = family.base_size+family.repeat*family.stride
    disabled = [i*side+j for i, row in enumerate(matrix) for j, v in enumerate(row) if not v]
    primes, residues = [], []
    for extra, prime in registered_moduli(initial_size, family.edge_count, family.stride):
        core, size, join, representatives = family.print_core(extra)
        support = printed_edge_support(prime, core, size, join, representatives, oracle)
        residues.append(matching_residue(family.vertices, family.edge_count, prime, support, disabled))
        primes.append(prime)
    return integer_from_residues(primes, residues)
