"""Measurements of the two private decoder tables on a shared physical query space."""

from collections import Counter
from fractions import Fraction
from itertools import product

from affine_orbit_tests_for_native_pair_merges import apply_columns, coordinate_solver, echelon, insert, solutions
from matching_energy_queries_on_sibling_restrictions import witness_from_missing
from three_gibbs_levels_on_adjacent_sat_restrictions import combine_gap_sources


BASE_COLUMNS = ((0, 1, 3), (3, 2, 0), (1, 0, 3), (2, 3, 0))
TABLES = 8


def local_table(kind, role):
    if kind not in range(4) or role not in (0, 1):
        raise ValueError("invalid bank or sibling role")
    return sum(((point >> (1 - role)) & 1) << j for j, point in enumerate(BASE_COLUMNS[kind]))


def missing_pairs(left, right):
    represented = {2 * ((left >> j) & 1) + ((right >> j) & 1) for j in range(3)}
    return set(range(4)) - represented


def decoder_histogram(left_bit, right_bit):
    """The four equally large visible banks. Both endpoints can be addressed in this control."""
    return Counter((local_table(c ^ left_bit, 0), local_table(c ^ right_bit, 1)) for c in range(4))


def inverse_flag_trial(counts, rng):
    """Sample the *calculated* Born probabilities of the exact finite circuit."""
    mass = sum(counts.values())
    slot = rng.randrange(TABLES * mass * mass)
    for pair, count in counts.items():
        if slot < count * count:
            return pair
        slot -= count * count
    return None


def witness_from_flags(clauses, variables, trial):
    """trial(rows, sites) measures one preparation/unpreparation flag on this switch."""
    def missing(rows, sites):
        while True:
            pair = trial(rows, sites)
            if pair is not None:
                return min(missing_pairs(*pair))
    return witness_from_missing(clauses, variables, missing)


def swap_statistics(left_blocks, right_blocks):
    """Density blocks include their table probabilities. Matrices describe the finite test."""
    import numpy as np
    if len(left_blocks) != TABLES or len(right_blocks) != TABLES:
        raise ValueError("expected the eight possible tables at both endpoints")
    weight = np.einsum("dij,eji->de", left_blocks, right_blocks).real
    excluded = tuple(sum(weight[d, e] for d, e in product(range(TABLES), repeat=2)
                         if a in missing_pairs(d, e)) for a in range(4))
    return weight, excluded


class PhysicalTernaryBank:
    """Complete numbered physical records indexed by a dyadic bank and private switches."""

    def __init__(self, extra_bits, decorated):
        if type(extra_bits) is not int or extra_bits < 0:
            raise ValueError("expected a nonnegative private field count")
        self.bits = extra_bits + 2
        repetitions = (self.bits + 1023) // 1024
        all_corners = tuple(tuple(v * s for v, s in enumerate(signs, 1))
                            for signs in product((-1, 1), repeat=3))
        perfect = tuple(c for c in all_corners if sum(v < 0 for v in c) % 2 == 0) * (2 * repetitions)
        far = all_corners * repetitions
        self.layouts = tuple(combine_gap_sources(broad, narrow)
                             for broad, narrow in ((perfect, perfect), (perfect, far), (far, far)))
        self.native = tuple(l.printing(decorated) for l in self.layouts)
        self.decorated = bool(decorated)
        self.block_size = self.native[0].block_size
        self.rows = self.native[0].rows
        if (self.bits > self.rows // self.block_size
                or any(p.rows != self.rows for p in self.native)
                or len({l.thresholds(decorated) for l in self.layouts}) != 1):
            raise ArithmeticError("templates disagree on their inventory or public calibration")

    @staticmethod
    def reply(tag):
        return BASE_COLUMNS[tag & 3].index(0)

    def row(self, tag, index):
        if type(tag) is not int or tag < 0 or tag.bit_length() > self.bits:
            raise ValueError("tag outside the dyadic bank")
        row = self.native[self.reply(tag)].row(index)
        block, offset = divmod(index, self.block_size)
        if block < self.bits and offset == 4 and (tag >> block) & 1:
            return row[0], row[1], -row[2]
        return row

    def tag_from_rows(self, read_row):
        """Invert the seed using one signed, site-local literal per private field."""
        return sum(int(read_row(i * self.block_size + 4)[2] < 0) << i for i in range(self.bits))


def enumerated_cycle_words(clauses, variables):
    """Recover words of an aligned signed equality cycle from its printed, padded checks."""
    length = variables - 1
    if length < 3 or len(clauses) != 4 * length:
        raise ValueError("expected a signed equality cycle with a proper padding bit")
    flip = []
    for i in range(length):
        u, v = i + 1, (i + 1) % length + 1
        packet = tuple(clauses[4*i:4*i+4])
        assigned = packet[0][1]
        if abs(assigned) != v or packet != tuple((a, b, pad)
                for a, b in ((-u, assigned), (u, -assigned)) for pad in (variables, -variables)):
            raise ValueError("unrecognized signed cycle packet")
        flip.append(int(assigned < 0))
    if sum(flip) % 2:
        return ()
    words = []
    for head in (0, 1):
        values = [head]
        for bit in flip[:-1]:
            values.append(values[-1] ^ bit)
        words.extend((tuple(values) + (0,), tuple(values) + (1,)))
    return tuple(words)


def cycle_endpoint(switch, variables, side, old_words):
    """Evaluate the one endpoint on the cycle family by projecting only four raw words."""
    if side not in (0, 1):
        raise ValueError("expected a sibling bit")
    for old, high, low, pad in product(old_words, (0, 1), (0, 1), (0, 1)):
        bits = (side, high, low, *old, pad)
        if len(bits) != variables:
            raise ValueError("cycle and switch site counts disagree")
        if all(any(bits[abs(v) - 1] == (v > 0) for v in row) for row in switch):
            return 1
    return 0


def exact_deterministic_exclusions(shared, left, right):
    """Observable amplitudes for deterministic labels under a supplied geometric-mean law."""
    mass = sum(shared.values())
    excluded = [Fraction()] * 4
    for w, weight in shared.items():
        for a in missing_pairs(left[w], right[w]):
            excluded[a] += weight
    return tuple(x / mass for x in excluded)


def affine_garbage_alignment(left, right):
    """Local parity masks align the common row space. Apply H to each remaining coordinate."""
    original = [tuple(left), tuple(right)]
    independent = []
    used = []
    for rows in original:
        if any(type(row) is not int or row < 0 for row in rows):
            raise ValueError("garbage rows must be nonnegative binary masks")
        basis = {}
        sites = [j for j, row in enumerate(rows) if insert(basis, row)]
        independent.append(tuple(rows[j] for j in sites))
        used.append(tuple(1 << j for j in sites))
    joint = independent[0] + independent[1]
    width = max(joint, default=0).bit_length()
    equations = [sum(((row >> j) & 1) << (i+1) for i, row in enumerate(joint)) for j in range(width)]
    dependencies = solutions(equations, len(joint))[1:]
    left_mask = (1 << len(independent[0])) - 1
    common = tuple(apply_columns(independent[0], witness & left_mask) for witness in dependencies)
    transforms = []
    for rows, coordinates in zip(independent, used):
        basis = echelon(common)
        residual = tuple(row for row in rows if insert(basis, row))
        solve = coordinate_solver(rows)
        transforms.append(tuple(apply_columns(coordinates, solve(row)) for row in common + residual))
    excess = sum(map(len, transforms)) - 2 * len(common)
    return len(common), tuple(transforms), Fraction(1, 4 << excess)
