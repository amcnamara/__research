"""Exact thermal transport from one affine sector of the named retained parity checks."""

from fractions import Fraction
from math import lcm

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from cold_parity_prefixes_on_hidden_signed_ladders import weighted_choice
from contracting_private_sat_blocks_with_weak_terminal_couplings import (
    SignedBlockCurve, fill_named_high_bits, log2_interval,
)
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from grouped_tree_selection import insert
from synthesizing_pauli_clause_updates import parity


def image(rows, word):
    return sum(parity(mask & word) << i for i, mask in enumerate(rows))


def minimum_degree_coordinates(masks, syndromes):
    """A minimum total occurrence set of named sites reading independent syndrome columns."""
    columns = {}
    degree = {}
    for j, row in enumerate(syndromes):
        for v in indices(row):
            columns[v] = columns.get(v, 0) | (1 << j)
    for row in masks:
        for v in indices(row):
            if v in columns:
                degree[v] = degree.get(v, 0) + 1
    independent = {}
    return tuple(v for v in sorted(columns, key=lambda v: (degree.get(v, 0), v))
                 if insert(independent, columns[v]))


def affine_loss_range(records):
    """Minimum and maximum literal loss, enumerating the rank of the attainable patterns."""
    columns = {}
    failed = 0
    for i, (mask, sign) in enumerate(records):
        failed |= sign << i
        for v in indices(mask):
            columns[v] = columns.get(v, 0) | (1 << i)
    basis = {}
    for col in columns.values():
        insert(basis, col)
    directions = tuple(basis.values())
    low = high = failed.bit_count()
    for j in range(1, 1 << len(directions)):
        # Consecutive reflected Gray words differ at the lowest set bit of j.
        failed ^= directions[(j & -j).bit_length()-1]
        count = failed.bit_count()
        low, high = min(low, count), max(high, count)
    return low, high


class PinnedRows:
    def __init__(self, records, site_count, pins, reference=0):
        self.records = tuple(records)
        self.pins = tuple(pins)
        self.site_count = site_count
        self.reference = reference
        if site_count < 0 or reference < 0 or reference >> len(self.pins):
            raise ValueError("invalid site count or reference sector")
        if any(sign not in (0, 1) for _, sign in self.records):
            raise ValueError("retained row targets must be bits")
        masks = [row for row, _ in self.records]
        if any(row < 0 or row.bit_length() > site_count for row in (*masks, *self.pins)):
            raise ValueError("row or pin uses an unknown named site")
        self.pivots = minimum_degree_coordinates(masks, self.pins)
        if len(self.pivots) != len(self.pins):
            raise ValueError("the supplied parity pins must be independent")
        pivot_mask = sum(1 << v for v in self.pivots)
        pivot_bits = tuple(1 << v for v in self.pivots)
        sectors = 1 << len(self.pins)
        self.shifts = [0]*sectors
        eliminators = {}
        for subset in range(sectors):
            shift = row_sum(pivot_bits, subset)
            self.shifts[image(self.pins, shift)] = shift
            pin_row = row_sum(self.pins, subset)
            eliminators[pin_row & pivot_mask] = pin_row, parity(subset & reference)
        self.reduced = []
        for row, target in self.records:
            cancel, bit = eliminators[row & pivot_mask]
            self.reduced.append((row ^ cancel, target ^ bit))
        self.nonconstant = tuple((row, target) for row, target in self.reduced if row)
        self.constant_loss = sum(sign for row, sign in self.reduced if not row)

    def in_reference(self, word):
        return word ^ self.shifts[image(self.pins, word) ^ self.reference]

    def reference_curve(self):
        return SignedBlockCurve.from_masks(self.nonconstant) if self.nonconstant else None

    def exact_reference_draw(self, weight):
        """Construct and verify the connected-block sampler only on this reference fiber."""
        if not 0 < weight <= 1:
            raise ValueError("the common thermal weight must be in (0,1]")
        curve = self.reference_curve()
        if curve is None:
            return lambda rng: self.in_reference(rng.getrandbits(self.site_count))
        chain = curve.chain(weight)

        def draw(rng):
            terminals, _ = chain.terminal_draw(rng)
            spins = chain.completed_spins(terminals, rng)
            word = fill_named_high_bits(self.nonconstant, self.site_count, spins, rng)
            return self.in_reference(word)
        return draw

    def toggled(self, shift):
        return tuple(i for i, (row, _) in enumerate(self.records) if parity(row & shift))


class SectorTransport:
    def __init__(self, pinned, weight):
        self.pinned = pinned
        self.weight = Fraction(weight)
        if not 0 < self.weight <= 1:
            raise ValueError("the common thermal weight must be in (0,1]")
        self.moves = []
        low_weights, high_weights = [], []
        for shift in pinned.shifts:
            changed = pinned.toggled(shift)
            low, high = affine_loss_range(pinned.reduced[i] for i in changed)
            min_change, max_change = len(changed)-2*high, len(changed)-2*low
            self.moves.append((changed, min_change))
            low_weights.append(self.weight**max_change)
            high_weights.append(self.weight**min_change)
        self.envelopes = tuple(high_weights)
        self.partition_ratio = (sum(low_weights)/len(self.moves), sum(high_weights)/len(self.moves))
        unit = lcm(*(x.denominator for x in high_weights))
        self.tickets = tuple(int(x*unit) for x in high_weights)

    def acceptance(self, base_word, sector_delta):
        changed, min_change = self.moves[sector_delta]
        failures = sum(parity(base_word & self.pinned.records[i][0]) ^ self.pinned.records[i][1]
                       for i in changed)
        exponent = len(changed)-2*failures-min_change
        if exponent < 0:
            raise ValueError("word violates the reference-sector envelope")
        return self.weight**exponent

    def draw(self, reference_draw, rng):
        """Return all named bits and the number of independent reference calls."""
        trials = 0
        while True:
            trials += 1
            delta = weighted_choice(self.tickets, rng)
            word = reference_draw(rng)
            if not 0 <= word < (1 << self.pinned.site_count) or image(self.pinned.pins, word) != self.pinned.reference:
                raise ValueError("the reference sampler returned a word outside its sector")
            accept = self.acceptance(word, delta)
            if rng.randrange(accept.denominator) < accept.numerator:
                return word ^ self.pinned.shifts[delta], trials

    def cold_integrated_interval(self, bits=8):
        if self.weight != Fraction(1, 256) or not self.pinned.records:
            raise ValueError("the included-row integral uses nonempty records and weight 1/256")
        curve = self.pinned.reference_curve()
        lo, hi = curve.integrated_interval(bits) if curve is not None else (0, 0)
        total = len(self.pinned.records)
        active = len(self.pinned.nonconstant)
        low_ratio, high_ratio = self.partition_ratio
        low_log = log2_interval(low_ratio, bits)[0]
        high_log = log2_interval(high_ratio, bits)[1]
        constants = self.pinned.constant_loss
        return ((constants + active*lo - high_log/8)/total,
                (constants + active*hi - low_log/8)/total)


def localize_model_error(actual, candidate):
    """Read a sparse set of physical coordinates that removes every spurious model dependency."""
    if len(actual) != len(candidate):
        raise ValueError("the two models must use the same row labels")
    if any(row < 0 for rows in (actual,candidate) for row in rows):
        raise ValueError("binary rows must be nonnegative masks")
    actual_basis, _ = fundamental(actual)
    _, model_cycles = fundamental(candidate)
    independent = {}
    for cycle in model_cycles:
        insert(independent, row_sum(actual, cycle))
    syndromes = tuple(independent.values())
    sites = minimum_degree_coordinates(actual, syndromes)
    marked = sum(1 << v for v in sites)
    kept = tuple(i for i, row in enumerate(actual) if not (row & marked))
    _, cycles = fundamental([candidate[i] for i in kept])
    true_kept = [actual[i] for i in kept]
    if any(row_sum(true_kept, cycle) for cycle in cycles):
        raise ArithmeticError("a false dependency survived the chosen site detections")
    p = len(sites)
    q = len(actual)-len(actual_basis)-len(model_cycles)+p
    return sites, kept, p, q, len(cycles)
