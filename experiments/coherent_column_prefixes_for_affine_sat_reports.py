"""List affine reports using coherent column-prefix masses and a bound on outside energy."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil, log

from affine_hulls_of_global_matching_scores import row_basis
from correcting_damaged_quadratic_columns_in_projected_sat_words import DamagedColumnReader, usable_margin
from estimating_fourier_agreement_from_paired_signed_star_queries import heavy_cosets
from forward_projected_words_after_two_sat_phase_tables import image
from quantum_source_fingerprint import character, fwht


def permits_rank(rho, outside, supported_columns, rank):
    """The angle between the supported plane and an affine first-output slice."""
    rho, outside = Fraction(rho), Fraction(outside)
    required = rho + outside - 2 * rho * outside - Fraction(supported_columns, 1 << rank)
    return required <= 0 or required ** 2 <= 4 * rho * (1 - rho) * outside * (1 - outside)


class CoherentPrefixReader(DamagedColumnReader):
    def column_reports(self, u, fitted, masks, floor, failure, rng):
        directions = [fitted.shift(h) for h in masks]
        dual = cache(fitted.dual)
        if not directions:
            return (0,)
        # A small full table fits inside the polynomial budget for these prefix estimates.
        trials = ceil(32 * log(8 * len(masks) / (floor * failure)) / floor ** 2)
        if self.size ** 2 <= len(masks) * trials:
            values = [dual(y) * self.tables.full_row(True, y).get(u, 0) for y in range(self.size)]
            mass = Counter()
            for frequency, coefficient in enumerate(fwht(values)):
                mass[image(frequency, directions)] += coefficient ** 2
            self.reads['exact column contractions'] += 1
            return [key for key, value in mass.items() if value >= self.size ** 2 * floor]

        def pair(shift, random):
            y, x, other = (random.getrandbits(self.width) for _ in range(3))
            return (character(u, x ^ other) * dual(y) * dual(y ^ shift)
                    * self.tables.sign(True, y, x) * self.tables.sign(True, y ^ shift, other))

        self.reads['sampled column contractions'] += 1
        return heavy_cosets(directions, floor, failure, pair, rng)

    def merged_reports(self, second_masks, second_offset, first_report, rho, density,
                       outside, bound, rng, *, failure=Fraction(1, 32)):
        rho, density, outside = map(Fraction, (rho, density, outside))
        masks = tuple(second_masks)
        if not (bound >= 1 and 0 < failure < 1 and 0 <= outside < rho <= 1
                and 0 <= 4 * density < rho - outside):
            raise ValueError("the heavy report must exceed the outside energy and the signed error allowance")
        if not 0 <= second_offset < 1 << len(masks) or any(not 0 <= h < self.size for h in masks):
            raise ValueError("invalid second-register affine report")
        margin = Fraction(1)
        while not usable_margin(rho - outside, 4 * density, margin):
            margin /= 2
        floor = margin ** 2 / bound
        self.columns = self.marginal_columns(floor, failure / 3, rng)
        fits = []
        for u in self.columns:
            bit = lambda v: self.tables.sign(False, u, v) < 0
            for row in self.fits(self.width, bit, failure / (3 * len(self.columns)), rng):
                fits.append((u, row))

        coarse = set()
        for u, row in fits:
            found = self.column_reports(u, row, masks, floor, failure / (3 * len(fits)), rng)
            coarse.update(c ^ second_offset for c in found)
        labels = set()
        for c in coarse:
            rows, offset = first_report(c)
            rows = tuple(rows)
            if not 0 <= offset < 1 << len(rows) or any(not 0 <= h < self.size for h in rows):
                raise ValueError("invalid first-register affine report")
            basis = row_basis(image(1 << j, rows) for j in range(self.width))
            if permits_rank(rho, outside, bound, len(basis)):
                possible = [offset]
                for direction in basis:
                    possible += [z ^ direction for z in possible]
                labels.update((z, c) for z in possible)
        return labels
