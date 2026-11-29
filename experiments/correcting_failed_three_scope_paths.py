"""Exact native sampling and relative counts on minimum-cost fixed-role path covers."""

from fractions import Fraction as F
from math import prod
from random import SystemRandom

from common_target_sector_coupling import sector_from_past
from degree_matching_for_three_junction_paths import tied_packet_centers
from paired_winding_at_native_junctions import restrict
from perfect_fano_winding import exact_boundary, exact_choice
from thermal_fano_exterior_sampling import ceil_log2
from three_junction_winding_on_five_external_bits import (
    JoinedPath, ThreeJunctionSource, passes_internal_pins, paths_by_center_matching,
)
from windable_table_exchange import fewest_interior_pins, windable_exchange_steps
from winding_at_signed_five_row_junctions import COLD, complete_source_word


def rational_coin(chance, rng):
    return chance >= 1 or rng.randrange(chance.denominator) < chance.numerator


def clipped_table(start, finish, level):
    scale = 1 << level
    return {x: max(F(a, scale), min(scale*a, finish[x])) for x, a in start.items()}


def exchange_steps(start, finish, reverse=False):
    """Rational bridges between two lists of positive unary or binary factors.

    Each step changes one local table. Reversing the orientation visits exactly
    the same intermediate laws in the opposite order.
    """
    levels = []
    for (scope, a), (other, b) in zip(start, finish, strict=True):
        if scope != other or a.keys() != b.keys():
            raise ValueError("sector tables must have common coordinates")
        levels.append(max(ceil_log2(max(F(v, b[x]), F(b[x], v))) for x, v in a.items()))
    subdivisions = 16*sum(levels)
    current = list(finish if reverse else start)
    indices = range(len(start)-1, -1, -1) if reverse else range(len(start))
    for i in indices:
        scope, a = start[i]
        b = finish[i][1]
        levels_to_visit = range(levels[i]-1, -1, -1) if reverse else range(levels[i])
        for level in levels_to_visit:
            left = clipped_table(a, b, level+int(reverse))
            right = clipped_table(a, b, level+int(not reverse))
            previous = left
            for j in range(1, subdivisions+1):
                following = {x: F((subdivisions-j)*v+j*right[x], subdivisions) for x, v in left.items()}
                yield tuple(current), scope, previous, following
                current[i] = (scope, following)
                previous = following


class CorrectedPathWinding(ThreeJunctionSource):
    """Choose a minimum-defect cover and retain every original thermal factor."""

    def __init__(self, clauses, decorated=False, pins=None, t=COLD, *, centers=None, pin_both=False):
        super().__init__(clauses, decorated, pins, t)
        if centers is None:
            centers = tied_packet_centers(self.groups)
            if centers is None:
                raise ValueError("supply fixed center roles for unrecognized packets")
        def width(path):
            return len(fewest_interior_pins(path, self.pins)[0])

        pairs = paths_by_center_matching(self.groups, self.incidences, self.signatures,
                                         self.pins, centers, minimum_defects=True,
                                         defect_width=None if pin_both else width)
        self.paths = tuple(JoinedPath(pair, self.incidences, self.signatures, self.pins,
                                      require_windable=False) for pair in pairs)
        self.failed = tuple(path for path in self.paths
                            if not path.windable() or not passes_internal_pins(path, self.pins))
        self.good_tables = [(p.external, p.table) for p in self.paths if p not in self.failed]
        self.local_sectors = None if pin_both else [fewest_interior_pins(path, self.pins) for path in self.failed]
        if pin_both:
            self.sector_sites = tuple(v for p in self.failed for v in p.internal if v not in self.pins)
        else:
            self.sector_sites = tuple(v for sites, _ in self.local_sectors for v in sites)
        self.sectors = 1 << len(self.sector_sites)
        self.exchange_bridge = exchange_steps if pin_both else windable_exchange_steps
        self.prepare_reference()

    def prepare_reference(self):
        """Upper envelope for the optional direct exterior proposal."""
        self.maxima = [max(p.table.values()) for p in self.failed]
        envelopes = [(p.external, dict.fromkeys(p.table, m)) for p, m in zip(self.failed, self.maxima)]
        self.reference = self.boundary_law(self.good_tables + envelopes)

    def sector_factors(self, label):
        fixed = self.pins | {v: (label >> i) & 1 for i, v in enumerate(self.sector_sites)}
        if self.local_sectors is not None:
            return [table[tuple(fixed[v] for v in sites)] for sites, table in self.local_sectors]
        tables = []
        for path in self.failed:
            for scope in path.scopes:
                exterior, table = restrict(scope, self.signatures[scope], fixed)
                tables.append((exterior, {x: F(w) for x, w in table.items()}))
        return tables

    def sector_law(self, label):
        return self.boundary_law(self.good_tables + self.sector_factors(label))

    def proposal_trial(self, rng):
        word = exact_boundary(self.reference, rng)
        chance = prod((p.table[tuple(word[v] for v in p.external)]/m
                       for p, m in zip(self.failed, self.maxima)), start=F(1))
        return word if rational_coin(chance, rng) else None

    def sector_boundary(self, rng):
        if len(self.reference.sites) <= 10:
            # The same finite base case used by the winding sampler gives exact sector masses.
            masses = [self.sector_law(i).relative_partition(F(1, 2), F(1, 2), rng)
                      for i in range(self.sectors)]
            label = exact_choice(range(self.sectors), masses, rng)
        else:
            def accept(source, target):
                lo, hi = sorted((source, target))
                ratio = F(1)
                for tables, scope, previous, following in self.exchange_bridge(
                        self.sector_factors(lo), self.sector_factors(hi), source == hi):
                    bits = ()
                    if scope:
                        word = exact_boundary(self.boundary_law(self.good_tables + list(tables)), rng)
                        bits = tuple(word[v] for v in scope)
                    ratio *= following[bits]/previous[bits]
                return rational_coin(ratio, rng)

            label = sector_from_past(self.sectors, accept, rng, favorable_rate=F(7, 8))
        return exact_boundary(self.sector_law(label), rng)

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        word = self.proposal_trial(rng)
        if word is None:
            word = self.sector_boundary(rng)
        word.update(self.pins)
        for path in self.paths:
            word.update(path.restore(word, rng))
        return complete_source_word(self.clauses, self.decorated, self.t, word, rng)

    def relative_partition(self, epsilon, failure, rng=None):
        rng = SystemRandom() if rng is None else rng
        if not 0 < epsilon <= 1 or not 0 < failure < 1:
            raise ValueError("expected relative accuracy in (0,1] and failure in (0,1)")
        per_sector = F(failure)/self.sectors
        total = sum(self.sector_law(i).relative_partition(epsilon, per_sector, rng)
                    for i in range(self.sectors))
        return self.full_scale()*total
