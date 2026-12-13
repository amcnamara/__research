"""Exact two-fiber odds for a fixed private program on buffered named SAT sites."""

from collections import defaultdict
from fractions import Fraction
from math import comb

from normalized_sat_rows_from_private_quantum_messages import draw_with_known_sector_masses


def binomial_imbalance_cap(rows, error):
    """Smallest nonnegative cap with one-sided fair-sign tail at most twice the TV budget."""
    error = Fraction(error)
    if rows < 1 or not 0 <= error <= 1:
        raise ValueError("expected positive row count and a probability error budget")
    tail = 0
    allowed = 2*error*(1 << rows)
    for misses in range(rows, rows//2, -1):
        tail += comb(rows,misses)
        if tail > allowed:
            return 2*misses-rows
    return 0


class BufferedSitePrograms:
    """Freeze each selected site's row neighbors and change only the selected sites."""

    def __init__(self, records, sites, count):
        self.records = tuple(records)
        if count < 1 or sites < 1:
            raise ValueError("a positive site count and a nonempty center set are required")
        incident = defaultdict(list)
        for i,(row,sign) in enumerate(self.records):
            if row <= 0 or row.bit_length() > sites or sign not in (0,1):
                raise ValueError("each retained row needs a nonempty named mask and a bit")
            remaining = row
            while remaining:
                bit = remaining & -remaining
                # Index by position. Keeping all one-hot masks as keys requires
                # quadratic bit storage and repeatedly colliding integer hashes.
                incident[bit.bit_length()-1].append(i)
                remaining ^= bit
        used = set()
        centers = []
        for position in sorted(incident):
            if used.isdisjoint(incident[position]):
                centers.append(1 << position)
                used.update(incident[position])
                if len(centers)==count:
                    break
        if len(centers) != count:
            raise ValueError("the greedy packing contains too few separated sites")
        self.sites = sites
        self.centers = sum(centers)
        self.changed = tuple(sorted(used))
        self.pinned = 0
        for i in self.changed:
            self.pinned |= self.records[i][0]

    def imbalance(self, canonical):
        if canonical < 0 or canonical.bit_length() > self.sites:
            raise ValueError("the word is outside the named site cube")
        misses = sum(((self.records[i][0] & canonical).bit_count()%2) ^ self.records[i][1]
                     for i in self.changed)
        return 2*misses-len(self.changed)

    def sector_odds(self, frame, weight):
        weight = Fraction(weight)
        if not 0 < weight <= 1:
            raise ValueError("a positive common thermal weight at most one is required")
        return weight**(-self.imbalance(frame))

    def draw(self, frame, weight, reference_fiber, measure_program, rng, *, imbalance_cap=None):
        """Return the canonical word and fresh copies used.

        reference_fiber(frame, rng) draws the ordinary Gibbs law conditional on y_pinned=g_pinned.
        measure_program(rng) measures an independent diagonal program, fixed across frames.
        Beyond a supplied cap, mix one direct measurement and the sign-favored bit equally.
        """
        if imbalance_cap is not None and imbalance_cap < 0:
            raise ValueError("the allowed absolute imbalance must be nonnegative")
        imbalance = self.imbalance(frame)
        weight = Fraction(weight)
        if not 0 < weight <= 1:
            raise ValueError("a positive common thermal weight at most one is required")
        y = reference_fiber(frame,rng)
        if y < 0 or y.bit_length()>self.sites or (y^frame)&self.pinned:
            raise ValueError("the sampler returned a word outside the reference fiber")
        if imbalance_cap is not None and abs(imbalance) > imbalance_cap:
            if rng.randrange(2):
                bit = measure_program(rng)
                if bit not in (0,1):
                    raise ValueError("the fixed measurement must return a bit")
                return y^(self.centers if bit else 0),1
            return y^(self.centers if imbalance > 0 else 0),0
        odds = weight**(-imbalance)
        bit,calls = draw_with_known_sector_masses((1,odds),measure_program,rng)
        return y^(self.centers if bit else 0),calls
