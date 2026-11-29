"""Compile intersecting parity errors with one private mediator per pair of rows."""

from flat_literal_corners_on_matching_gates import flat_guarded_cnf
from native_collision_penalties import NativeCollisionPenalties, parity_orbit


class ReferenceFreeCollisionPenalties:
    """Direct three-site parity orbits and a split four-site contrast on a linear source."""

    def __init__(self, clauses, repetition, strong_repetition=None):
        # The original compiler supplies its signed parity equations and checked
        # incidence pairs. All newly allocated names below are private mediators.
        source = NativeCollisionPenalties(clauses, repetition, 1)
        if strong_repetition is None:
            strong_repetition = repetition
        if type(strong_repetition) is not int or strong_repetition < repetition:
            raise ValueError("the second leg must repeat at least as often as the first")
        self.base = source.base
        self.names = source.names
        self.rhs = source.rhs
        self.pairs = source.pairs
        self.base_variables = source.reference - 1
        self.variables = self.base_variables + len(self.pairs)
        self.repetition = repetition
        self.strong_repetition = strong_repetition

    def channels(self):
        """Yield four distinct sites, their favored parity, and the one-based mediator."""
        for i, (left, right) in enumerate(self.pairs):
            contrast = tuple(sorted(set(self.names[left]) ^ set(self.names[right])))
            yield contrast, self.rhs[left] ^ self.rhs[right] ^ 1, self.base_variables + i + 1

    def row_blocks(self):
        """Yield (ordered clauses, repetition count), including each base clause once."""
        for row in self.base:
            yield (row,), 1
        for (left, right), ((a, b, c, d), parity, mediator) in zip(self.pairs, self.channels()):
            yield tuple(parity_orbit(self.names[left], self.rhs[left])), self.repetition
            yield tuple(parity_orbit(self.names[right], self.rhs[right])), self.repetition
            yield tuple(parity_orbit((a, b, mediator), 0)), self.repetition
            yield tuple(parity_orbit((c, d, mediator), parity)), self.strong_repetition

    def rows(self):
        """Stream the individual signed ternary rows with their stated multiplicities."""
        for clauses, count in self.row_blocks():
            for _ in range(count):
                yield from clauses

    def extend_minimum(self, raw_word):
        """Minimize ordinary loss at fixed base bits by satisfying every second leg."""
        if type(raw_word) is not int or not 0 <= raw_word < 1 << self.base_variables:
            raise ValueError("base word lies outside its packed raw register")
        packed = bytearray(raw_word.to_bytes((self.variables + 7) // 8, "little"))
        for (_, _, c, d), parity, mediator in self.channels():
            c_bit = packed[(c - 1) // 8] >> ((c - 1) % 8)
            d_bit = packed[(d - 1) // 8] >> ((d - 1) % 8)
            value = (c_bit ^ d_bit ^ parity) & 1
            packed[(mediator - 1) // 8] |= value << ((mediator - 1) % 8)
        return int.from_bytes(packed, "little")


def guarded_reference_free_collision_source(clauses, variables, padding=1, extra_precision=0):
    """Return the collision compiler, marked base-row index, minimizing word and loss."""
    if type(extra_precision) is not int or extra_precision < 0:
        raise ValueError("extra precision must be a nonnegative integer")
    lift, marked, valuation = flat_guarded_cnf(clauses, variables, padding)
    gates = len(lift.gates)
    repetition = 11 * (gates + extra_precision)
    source = ReferenceFreeCollisionPenalties(lift.signed_rows(), repetition, repetition + 1)
    optimum = source.extend_minimum(lift.raw_witness(valuation(0)))
    return source, marked, optimum, repetition * len(source.pairs) + 4 * gates
