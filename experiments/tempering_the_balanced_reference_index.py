"""Reference-ball masses, literal unique-witness comparators and a filtered index update."""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb

from balanced_native_witnesses_from_seven_windows import reference_switch
from balanced_native_witnesses_from_seven_windows import balanced_physical_layout
from completing_balanced_physical_witnesses import balanced_full_sampler
from counting_witnesses_from_coarse_physical_bits import canonical_input, powered_reference_source


def forced_source(size, witness):
    """Seven signed clauses at each consecutive triple leave one prescribed source word."""
    if size < 3 or not 0 <= witness < 1 << size:
        raise ValueError("supply a source word on at least three bits")
    rows = []
    for i in range(size - 2):
        allowed = tuple((witness >> (i + t)) & 1 for t in range(3))
        for corner in product((0, 1), repeat=3):
            if corner != allowed:
                rows.append(tuple(-(i+t+1) if bit else i+t+1 for t, bit in enumerate(corner)))
    return rows


def read_forced_word(size, rows):
    """Recover the missing false corner at each scope and combine its three bits."""
    corners = {}
    for row in rows:
        if len(row) != 3 or len({abs(v) for v in row}) != 3 or any(
                type(v) is not int or not 1 <= abs(v) <= size for v in row):
            raise ValueError("expected proper signed triples on the declared names")
        a = sorted(row,key=abs)
        scope = tuple(abs(v) for v in a)
        corners.setdefault(scope,set()).add(sum((v < 0) << j for j,v in enumerate(a)))
    assignment = {}
    for scope,forbidden in corners.items():
        possible = set(range(8))-forbidden
        if len(possible) != 1:
            raise ValueError("each scope must force one corner")
        value = possible.pop()
        for j,v in enumerate(scope):
            bit = (value >> j)&1
            if assignment.setdefault(v,bit) != bit:
                raise ValueError("inconsistent forced corners")
    if len(assignment) != size:
        raise ValueError("some declared variables are unconstrained")
    return sum(bit << (v-1) for v,bit in assignment.items())


def ball_count(dimension, radius):
    if dimension < 0:
        raise ValueError("negative Hamming dimension")
    return sum(comb(dimension, d) for d in range(min(radius, dimension) + 1))


def reference_near_count(size, witness, index, radius):
    """Original words with free prefix of length index and zero suffix within the ball."""
    if not 0 <= index <= size or not 0 <= witness < 1 << size or radius < 0:
        raise ValueError("invalid reference index, source word or edit radius")
    forced_disagreements = (witness >> index).bit_count()
    return ball_count(index, radius - forced_disagreements)


def reference_cut_masses(size, witness, radius):
    """Near-reference and switch-one masses under uniform indices and ideal balanced reports."""
    near = sum(Fraction(reference_near_count(size, witness, j, radius), (1 << j) + 1)
               for j in range(size + 1)) / (size + 1)
    one = sum(Fraction(1, (1 << j) + 1) for j in range(size + 1)) / (size + 1)
    return near, one


def literal_true(literal, word):
    return ((word >> (abs(literal) - 1)) & 1) ^ int(literal < 0)


@dataclass(frozen=True)
class IndexedComparator:
    index: int
    forced_bits: int
    suffix_bits: int
    target: int
    declared: int
    switch: int
    guarded_rows: tuple
    ternaries: tuple

    def lift(self, arm, word, unused=0):
        width = self.forced_bits + self.suffix_bits
        if not 0 <= word < 1 << width or arm not in (0, 1):
            raise ValueError("invalid source report")
        used = self.switch + len(self.ternaries)
        if not 0 <= unused < 1 << (self.declared - used):
            raise ValueError("unused helper padding exceeds declared names")
        result = word | (arm << (self.switch-1)) | (unused << used)
        for j, (a, b, _) in enumerate(self.ternaries):
            result |= (literal_true(a, word) | literal_true(b, word)) << (self.switch + j)
        return result

    def draw_witness(self, rng):
        """Uniform full logical witness, including the comparator's free helper padding."""
        choice = rng.randrange((1 << self.index) + (1 << self.suffix_bits))
        if choice < 1 << self.index:
            arm, word = 0, choice
        else:
            arm = 1
            word = self.target | ((choice - (1 << self.index)) << self.forced_bits)
        extra = self.declared - self.switch - len(self.ternaries)
        return self.lift(arm, word, rng.getrandbits(extra))


def indexed_comparator(size, witness, index, copies=None):
    return comparator_from_rows(size, forced_source(size, witness), index, copies)


def comparator_from_rows(size, source, index, copies=None):
    source = tuple(source)
    witness = read_forced_word(size, source)
    if copies is None:
        declared, rows, switch = reference_switch(size, source, index)
        return IndexedComparator(index, size, 0, witness, declared, switch, tuple(rows), tuple(source))
    declared, rows, switch = powered_reference_source(size, source, copies, index)
    base = canonical_input(size, source)
    ternaries = tuple(tuple(v + h*size if v > 0 else v - h*size for v in row)
                      for h in range(copies) for row in base)
    target = sum(witness << (h*size) for h in range(copies))
    return IndexedComparator(index, size*copies, 4, target, declared, switch, tuple(rows), ternaries)


def legal_crossing(old_report, new_report, radius):
    old_arm, old_word = old_report
    new_arm, new_word = new_report
    return old_arm == new_arm or (old_word ^ new_word).bit_count() <= radius


def filtered_index_update(index, state, balanced, far, radius, draw_at, readout, rng):
    """One reversible physical update using exact normalized draws at the proposed index.

    The index proposal is half identity and half transposition of the balanced and far
    indices. readout(index, full_state) extracts the comparator switch and original bits.
    A rejection keeps the entire prior physical state and its index.
    """
    if not 0 <= balanced < far or not 0 <= index <= far or radius < 0:
        raise ValueError("invalid balanced index, maximal index or edit radius")
    proposed = index
    if rng.randrange(2):
        if index == balanced:
            proposed = far
        elif index == far:
            proposed = balanced
    candidate = draw_at(proposed, rng)
    if legal_crossing(readout(index, state), readout(proposed, candidate), radius):
        return proposed, candidate
    return index, state


def report_addresses(layout, width):
    """Named output indices giving each original absolute orientation and the reference switch."""
    prefix = layout.code.width + 2
    # The guarded cut begins with its own switch and anchor, then all old names.
    sites = layout.code.start[3:3+width+1]
    if len(sites) != width+1:
        raise ValueError("the physical code has too few old orientations")
    return [tuple(range(prefix+24*s, prefix+24*s+24)) for s in sites]


def named_report(addresses, full_state):
    bits, _ = full_state
    parities = [sum(bits[v] for v in address) % 2 for address in addresses]
    return parities[-1], sum(b << j for j,b in enumerate(parities[:-1]))


def prepare_physical_reference_walk(size, source, radius, retained=1, *, copies=None, tolerance=None):
    """Return an exact indexed initializer and an update of its full named physical state."""
    rows = tuple(tuple(row) for row in source)
    read_forced_word(size, rows)
    balanced = 0 if copies is None else 4
    far = size if copies is None else copies*size+4
    if not 0 <= radius <= far:
        raise ValueError("invalid source edit radius")

    @lru_cache(maxsize=3)
    def at(index):
        item = comparator_from_rows(size, rows, index, copies)
        draw = balanced_full_sampler(item.declared, item.guarded_rows, retained,
                                     item.draw_witness, tolerance=tolerance)
        layout, _ = balanced_physical_layout(item.declared, item.guarded_rows, retained,
                                             tolerance=tolerance)
        return draw, report_addresses(layout, far)

    def draw_at(index,rng):
        return at(index)[0](rng)

    def readout(index,state):
        return named_report(at(index)[1],state)

    def step(index,state,rng):
        return filtered_index_update(index,state,balanced,far,radius,draw_at,readout,rng)
    return draw_at, step
