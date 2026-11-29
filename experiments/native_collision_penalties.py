"""Price intersections of parity errors using ordinary signed ternary clauses."""

from collections import defaultdict
from itertools import combinations

from flat_literal_corners_on_matching_gates import flat_guarded_cnf


def parity_orbit(triple, good_parity):
    """Four clauses whose total loss is one exactly on the other parity."""
    for mask in range(8):
        if mask.bit_count() % 2 != good_parity:
            yield tuple(-site if mask & (1 << j) else site for j, site in enumerate(triple))


class NativeCollisionPenalties:
    """An explicit row stream on a proper linear source, with a free reference bit."""

    def __init__(self, clauses, repetition, reference_repeats, *, pair_repetitions=None):
        if any(type(n) is not int or n < 1 for n in (repetition, reference_repeats)):
            raise ValueError("both repeat counts must be positive integers")
        self.base = tuple(tuple(row) for row in clauses)
        if not self.base:
            raise ValueError("expected a nonempty source")
        self.names = []
        self.rhs = []
        incident = defaultdict(list)
        for index, row in enumerate(self.base):
            if len(row) != 3 or any(type(x) is not int or x == 0 for x in row):
                raise ValueError("expected three signed site names per row")
            names = tuple(abs(x) for x in row)
            if len(set(names)) != 3:
                raise ValueError("a row repeats a site")
            self.names.append(names)
            self.rhs.append((1 + sum(x < 0 for x in row)) % 2)
            for site in names:
                incident[site].append(index)
        pairs = [pair for indices in incident.values() for pair in combinations(indices, 2)]
        if len(set(pairs)) != len(pairs):
            raise ValueError("two source rows share multiple sites")
        self.pairs = tuple(sorted(pairs))
        overrides = {} if pair_repetitions is None else dict(pair_repetitions)
        if overrides.keys() - set(self.pairs):
            raise ValueError("repetition override requires an intersecting base-row pair")
        if any(type(n) is not int or n < 1 for n in overrides.values()):
            raise ValueError("each named pair repetition must be a positive integer")
        self.pair_repetitions = tuple(overrides.get(pair, repetition) for pair in self.pairs)
        self.repetition = repetition
        self.reference_repeats = reference_repeats
        self.reference = max(incident) + 1
        self.variables = self.reference + 3*len(self.pairs) + 2

    def channels(self):
        """Each four-site parity uses a fresh mediator between its first and last pair."""
        for index, (left, right) in enumerate(self.pairs):
            a, b = self.names[left], self.names[right]
            mediator = self.reference + 3*index + 1
            yield (*a, self.reference), self.rhs[left], mediator
            yield (*b, self.reference), self.rhs[right], mediator+1
            contrast = tuple(sorted(set(a) ^ set(b)))
            yield contrast, self.rhs[left] ^ self.rhs[right] ^ 1, mediator+2

    def rows(self):
        """Iterate over the full augmented ordinary source, keeping repeats explicit."""
        yield from self.base
        for channel, ((a, b, c, d), parity, mediator) in enumerate(self.channels()):
            orbit = (*parity_orbit((a, b, mediator), 0),
                     *parity_orbit((c, d, mediator), parity))
            for _ in range(self.pair_repetitions[channel // 3]):
                yield from orbit
        u, v = self.variables-1, self.variables
        for _ in range(self.reference_repeats):
            for first in (u, -u):
                for second in (v, -v):
                    yield -self.reference, first, second

    def extend_minimum(self, raw_word, reference_value=0):
        """Fill all new names at minimum ordinary loss for the supplied base and reference."""
        if type(raw_word) is not int or not 0 <= raw_word < 1 << (self.reference-1):
            raise ValueError("base word lies outside its packed raw register")
        if reference_value not in (0, 1):
            raise ValueError("expected a binary reference value")
        initial = raw_word | (reference_value << (self.reference-1))
        packed = bytearray(initial.to_bytes((self.variables+7)//8, "little"))
        for (a, b, _, _), _, mediator in self.channels():
            left = packed[(a-1)//8] >> ((a-1) % 8)
            right = packed[(b-1)//8] >> ((b-1) % 8)
            packed[(mediator-1)//8] |= ((left ^ right) & 1) << ((mediator-1) % 8)
        return int.from_bytes(packed, "little")


def guarded_collision_source(clauses, variables, padding=1, extra_precision=0):
    """Return the row generator, zero-based marked row, optimal raw word and minimum loss.

    Each extra bit of requested precision increases the repetition scale by one.
    The source can be streamed; the public optimum does not enumerate repeated rows.
    """
    if type(extra_precision) is not int or extra_precision < 0:
        raise ValueError("extra precision must be a nonnegative integer")
    lift, marked, valuation = flat_guarded_cnf(clauses, variables, padding)
    gates = len(lift.gates)
    scale = gates + extra_precision
    source = NativeCollisionPenalties(lift.signed_rows(), 11*scale, 21*scale)
    baseline = source.extend_minimum(lift.raw_witness(valuation(0)))
    return source, marked, baseline, source.repetition*len(source.pairs) + 4*gates


def rows_pinning_supplied_list(lift, matching_raw, precision_bits):
    """Preserve the complete base fiber of the supplied matching at the original temperature.

    For a FlatMatchingCircuitLift, after the new private sites are discarded the
    target conditional law has reverse moment at most exp(2^(-precision_bits)).
    """
    if type(precision_bits) is not int or precision_bits < 0:
        raise ValueError("precision bits must be a nonnegative integer")
    if type(matching_raw) is not int or not 0 <= matching_raw < 1 << (2*lift.fibers):
        raise ValueError("matching word lies outside its packed raw register")
    base = list(lift.signed_rows())
    corrected = []
    occupied = set()
    for row in base:
        names = tuple(abs(literal) for literal in row)
        parity = sum((matching_raw >> (site-1)) & 1 for site in names) % 2
        rhs = (1 + sum(literal < 0 for literal in row)) % 2
        if parity != rhs:
            if occupied.intersection(names):
                raise ValueError("supplied word has intersecting parity errors")
            occupied.update(names)
        corrected.append((names, parity))
    yield from base
    repeats = 350 + len(base).bit_length() + precision_bits
    for names, parity in corrected:
        orbit = tuple(parity_orbit(names, parity))
        for _ in range(repeats):
            yield from orbit
