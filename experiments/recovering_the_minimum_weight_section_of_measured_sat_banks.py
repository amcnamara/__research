"""Recognize the residual bank-parity channel by its physical row space and solve its priced section."""

from collections import Counter
from fractions import Fraction
from math import ceil

from constructing_failure_cells import reduce_rows
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes
from named_parities_on_observed_planar_sat_fibers import impose, physical_checks


def basis_of(rows):
    reduced = reduce_rows(rows)
    if reduced is None:
        raise ValueError("the affine observations are inconsistent")
    return {mask.bit_length() - 1: (mask, rhs) for mask, rhs in reduced}


def residue(mask, basis):
    rhs = 0
    while mask:
        row = basis.get(mask.bit_length() - 1)
        if row is None:
            break
        mask ^= row[0]
        rhs ^= row[1]
    return mask, rhs


def section_budget(n, thick, boundary, feature_rank, single_site=False):
    """All N features count here, including the padded sites fixed to zero or one."""
    repetitions = 2*n + 31
    cap = Fraction(315*n, 32) + Fraction(135*n, 16*repetitions)
    base = 7*n + Fraction(7*thick - boundary, 2)
    max_weight = ceil((cap - base) / 2) - 1
    slack = cap - base - 2*max_weight
    residual_rank = (4 + int(single_site))*n + 2*thick + feature_rank
    density = Fraction(363 if single_site else 307, 56)
    excess = residual_rank - density*n
    dimension = n - feature_rank
    assert 0 < slack <= 2
    assert 7*excess == (dimension + 8*(feature_rank-max_weight) + 2*boundary
                        + Fraction(135*n, 4*repetitions) - 4*slack)
    return max_weight, excess


def registered_inventory(layout, repeats):
    """Verify the weights and sign orientations used to price the extracted representatives."""
    mixed_signs = {v: dict(end) for v, end in layout.mixed.items()}
    ordinary = Counter()
    mixed = Counter()
    wholly_fixed = 0
    for kind, groups, ends, weight in layout.prices.tables:
        if kind == 0:
            ordinary[tuple(sorted(groups))] += weight
            for v, end in zip(groups, ends, strict=True):
                special = layout.special[v][0]
                if any(sign != (mixed_signs[v][s] ^ (s == special)) for s, sign in end):
                    raise ValueError("an ordinary contact changed a calibrated literal")
        elif kind == 1:
            v = groups[0]
            mixed[v] += weight
            if dict(ends[0]) != mixed_signs[v] or any(
                    ((layout.fixed >> s) & 1) == sign for s, sign in ends[1]):
                raise ValueError("the mixed contact or its fixed partner changed")
        else:
            wholly_fixed += weight
    weights = set(ordinary.values())
    if len(weights) != 1:
        raise ValueError("the ordinary edges do not have one common multiplicity")
    strength, = weights
    if (strength not in (1, repeats) or
            any(layout.graph.degree(v) != 3 or mixed[v] != 2*strength for v in layout.order) or
            wholly_fixed != 3*len(layout.order) or layout.prices.prices(layout.fixed).actual[2]):
        raise ValueError("the input is outside the registered planar price schedule")
    return strength


class ReceivedBankSection:
    """Acquire a representative for every measured feature word, allowing arbitrary equivalent rows."""

    def __init__(self, printed, pins, observations):
        self.layout = layout = MeasuredCoverLanes(printed)
        if layout.pins != pins:
            raise ValueError("expected the registered signed pin frame")
        self.observations = tuple(observations)
        self.spins = tuple(layout.order)
        self.n = len(self.spins)
        self.repeats = 2*self.n + 31
        self.pivots = (7*self.repeats + 6)*self.n // 2
        self.input_strength = registered_inventory(layout, self.repeats)
        # Falsity coordinates relative to the actual mixed literal at every free site.
        self.origin = layout.fixed
        for end in layout.mixed.values():
            self.origin |= sum(sign << site for site, sign in end)
        measured = [(mask & ~layout.ref.pinned, rhs ^ ((mask & self.origin).bit_count() & 1))
                    for mask, rhs in physical_checks(layout.native, self.observations)]
        given = basis_of(measured)
        self.forced = 0
        self.directions = []
        allowed = []
        thick = set()
        for v in self.spins:
            end = layout.mixed[v]
            fixed = {s for s, _ in end if residue(1 << s, given) == (0, 1)}
            p = len(fixed) // 2
            selected = set(layout.slots[0][:p] + layout.slots[1][:p])
            if p not in (2, 3) or fixed != {s for s, _ in end if layout.layers[s] in selected}:
                raise ValueError("the observed forced lanes do not form the calibrated nested lists")
            if p == 3:
                thick.add(v)
            forced = sum(1 << s for s in fixed)
            self.forced |= forced
            parity = sum(1 << s for s, _ in end)
            if residue(parity, given) != (0, 0):
                raise ValueError("the measured rows do not force even mixed falsity")
            feature = sum(1 << s for s, _ in layout.opposite[v] if s not in fixed)
            self.directions.append((1 << layout.special[v][0]) | (feature & -feature))
            allowed.extend((1 << s, 0) for s in fixed)
            allowed.extend(((parity, 0), (feature, 0)))
        space = basis_of(allowed)
        if any(residue(mask, space)[0] for mask, _ in measured):
            raise ValueError("a measurement distinguishes words within a priced feature section")
        feature_rows = []
        for mask, rhs in measured:
            projected = sum(((mask & d).bit_count() & 1) << i for i, d in enumerate(self.directions))
            feature_rows.append((projected, rhs ^ ((mask & self.forced).bit_count() & 1)))
        pivots = basis_of(feature_rows)
        self.equations = [(j, *pivots[j]) for j in sorted(pivots)]
        self.free = tuple(j for j in range(self.n) if j not in pivots)
        self.rank = len(pivots)
        boundary = sum((u in thick) != (v in thick) for u, v in layout.graph.edges)
        self.max_weight, self.excess = section_budget(self.n, len(thick), boundary, self.rank)

    def features(self, index):
        if index < 0 or index >= 1 << len(self.free):
            raise ValueError("free-coordinate index outside the feasible sections")
        seed = sum(((index >> i) & 1) << j for i, j in enumerate(self.free))
        return impose(seed, self.equations)

    def complete(self, features):
        if (features < 0 or features.bit_length() > self.n or
                any((features & mask).bit_count() % 2 != rhs for _, mask, rhs in self.equations)):
            raise ValueError("incompatible measured features")
        word = self.origin ^ self.forced
        for i, direction in enumerate(self.directions):
            if features >> i & 1:
                word ^= direction
        cost, named = self.layout.native.complete(word)
        if ((features.bit_count() <= self.max_weight) !=
                (16 * self.repeats * cost < 45 * self.pivots * self.input_strength)):
            raise ArithmeticError("the named cost disagrees with the feature cutoff")
        if any(sum(named[v] for v in row) % 2 != b for row, b in self.observations):
            raise ArithmeticError("named completion changed the supplied observations")
        return cost, named

    def passing_word(self):
        for index in range(1 << len(self.free)):
            features = self.features(index)
            if features.bit_count() <= self.max_weight:
                return self.complete(features)[1]
        return None
