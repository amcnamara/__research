"""List coarse two-phase reports by looking for Walsh coefficients on random affine slices."""
from fractions import Fraction
from functools import cache
from math import ceil, log, sqrt

from affine_hulls_of_global_matching_scores import row_basis
from correcting_damaged_quadratic_columns_in_projected_sat_words import DamagedColumnReader, usable_margin
from estimating_fourier_agreement_from_paired_signed_star_queries import combine
from forward_projected_words_after_two_sat_phase_tables import image
from listing_two_phase_words_with_conditional_walsh_queries import list_scalar


class MergedQuadraticReader(DamagedColumnReader):
    """Near-quadratic exceptional columns and an optional bounded-incidence ordinary part."""

    def merged_labels(self, second_rows, second_offset, first_report, rho, weighted_density,
                      q, rng, *, failure=Fraction(1,32), ordinary_incidence=0, first_image_cap=None):
        rho, density = Fraction(rho), Fraction(weighted_density)
        second_rows = tuple(second_rows)
        if not (0 < rho <= 1 and 0 <= 4 * density < rho and 0 < failure < 1):
            raise ValueError('expected a positive measured margin, column bound and confidence')
        if min(q, ordinary_incidence) < 0 or not (q or ordinary_incidence):
            raise ValueError('a positive exceptional or ordinary column bound is required')
        if ordinary_incidence and (not isinstance(first_image_cap, int) or first_image_cap < 1):
            raise ValueError('ordinary columns require a bound on the desired first-report image size')
        if any(r < 0 or r >= self.size for r in second_rows) or not 0 <= second_offset < 1 << len(second_rows):
            raise ValueError('invalid affine second-report map')
        margin = Fraction(1)
        while not usable_margin(rho, 4 * density, margin):
            margin /= 2
        # Split the mass in proportion to q and 2L. The exceptional and ordinary
        # restricted Walsh searches then have the same coefficient threshold.
        column_floor = margin**2 / (q + 2 * ordinary_incidence)
        self.columns = ()
        coarse = set()
        if q:
            coarse.update(self.exceptional_reports(second_rows, column_floor, q == 1 and not ordinary_incidence,
                                                   failure / (2 if ordinary_incidence else 1), rng))
        if ordinary_incidence:
            coarse.update(self.ordinary_reports(second_rows, ordinary_incidence, 2 * column_floor, rho,
                                                failure / (2 if q else 1), rng))
        image_cap = first_image_cap if ordinary_incidence else q / rho
        labels = set()
        for raw in coarse:
            c = raw ^ second_offset
            rows, offset = first_report(c)
            if any(r < 0 or r >= self.size for r in rows) or not 0 <= offset < 1 << len(rows):
                raise ValueError('invalid affine first-report map')
            basis = row_basis(image(1 << j, rows) for j in range(self.width))
            if (1 << len(basis)) <= image_cap:
                values = [offset]
                for v in basis:
                    values += [z ^ v for z in values]
                labels.update((z, c) for z in values)
        return labels

    def exceptional_reports(self, second_rows, floor, singleton, failure, rng):
        if singleton:
            # A Boolean first row with one possible Fourier address is a signed character.
            self.columns = (self.forward.forward(0)[0],)
            self.reads['singleton first-sign probes'] += self.width + 1
        else:
            self.columns = self.marginal_columns(floor, failure / 4, rng)
        fits = []
        for u in self.columns:
            bit = lambda v: self.tables.sign(False, u, v) < 0
            fits.extend(self.fits(self.width, bit, failure / (4 * len(self.columns)), rng))
        self.reads['quadratic candidates'] += len(fits)
        repeats = ceil(2 * log(4 * max(1, len(fits)) / (floor * failure)) / floor)
        tolerance = failure / (4 * max(1, repeats * len(fits)))
        coarse = set()
        for row in fits:
            # If the quadratic polar matrix is P, the second output is P times the
            # frequency of the dual-signed function. Symmetry gives these transpose rows.
            directions = [row.shift(h) for h in second_rows]
            dual = cache(row.dual)
            for _ in range(repeats):
                x, base = rng.getrandbits(self.width), rng.getrandbits(self.width)
                def slice_sign(t, _random):
                    y = base ^ combine(directions, t)
                    return dual(y) * self.tables.sign(True, y, x)
                found = list_scalar(len(directions), slice_sign, sqrt(float(floor / 2)),
                                    tolerance, rng, exact=True)
                coarse.update(found)
                self.reads['random affine slices'] += 1
        return coarse

    def ordinary_reports(self, second_rows, incidence, floor, rho, failure, rng):
        first_cut = sqrt(float(floor / (4 * incidence)))
        second_cut = sqrt(float(floor / 4))
        repeats = ceil(2 * log(4 / (rho * failure)) / floor)
        coarse = set()
        for _ in range(repeats):
            y = rng.getrandbits(self.width)
            addresses = self.first_row_hits(y, first_cut, failure / (4 * repeats), rng)
            shift = image(y, second_rows)
            tolerance = failure / (4 * repeats * max(1, len(addresses)))
            for u in addresses:
                base = rng.getrandbits(self.width)
                def slice_sign(t, _random):
                    return self.tables.sign(False, u, base ^ combine(second_rows, t))
                found = list_scalar(len(second_rows), slice_sign, second_cut, tolerance, rng, exact=True)
                coarse.update(c ^ shift for c in found)
                self.reads['ordinary second-row slices'] += 1
        return coarse
