"""Forward two-phase projected listing with unnamed structured high-incidence columns."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import ceil, log, sqrt

from affine_hulls_of_global_matching_scores import row_basis
from estimating_fourier_agreement_from_paired_signed_star_queries import heavy_cosets
from forward_projected_words_after_two_sat_phase_tables import ForwardProjectedRows, image
from listing_two_phase_words_with_conditional_walsh_queries import list_scalar
from quantum_source_fingerprint import character, fwht
from reading_projected_phase_words_with_quadratic_collision_rows import QuadraticRow


class HiddenColumnReader:
    """Only the public first/second entry evaluators, the half width and resource bounds enter."""

    def __init__(self, width, first_bit, second_bit, *, quadratic_fits=None):
        self.forward = ForwardProjectedRows(width, first_bit, second_bit)
        self.tables = self.forward.tables
        self.width, self.size = width, 1 << width
        self.reads = Counter()
        self.columns = ()
        self.quadratic_fits = quadratic_fits

    def first_row_hits(self, y, cutoff, failure, rng):
        row = self.tables.row(True, y, cutoff / 2, cutoff / 8, failure, rng)
        return [u for u, value in row.items() if abs(value) >= cutoff / 2]

    def marginal_columns(self, theta, failure, rng):
        """One row search proposes columns. Paired first-sign products estimate their masses."""
        draws = ceil(2 * log(4 / (theta * failure)) / theta)
        ys = range(self.size) if self.size <= draws else (rng.randrange(self.size) for _ in range(draws))
        candidates = set()
        for y in ys:
            candidates.update(self.first_row_hits(y, sqrt(theta / 2), failure / (4 * draws), rng))
        if not candidates:
            return ()
        totals = dict.fromkeys(sorted(candidates), 0)
        trials = ceil(8 * log(4 * len(candidates) / failure) / theta**2)
        for _ in range(trials):
            x, other, y = (rng.randrange(self.size) for _ in range(3))
            response = self.tables.sign(True, y, x) * self.tables.sign(True, y, other)
            for u in totals:
                totals[u] += response * character(u, x ^ other)
        self.reads['paired first-row trials'] += trials
        return tuple(u for u, total in totals.items() if total >= theta * trials / 2)

    def exceptional_offsets(self, theta, failure, rng):
        self.columns = self.marginal_columns(theta, failure / 3, rng)
        offsets = set()
        tau = sqrt(theta)
        draws = ceil(2 * log(4 * max(1, len(self.columns)) / (theta * failure)) / tau)
        for u in self.columns:
            bit = lambda v: self.tables.sign(False, u, v) < 0
            if self.quadratic_fits is None:
                try:
                    fits = [QuadraticRow(self.width, bit)]
                except ValueError:
                    self.reads['skipped singular fits'] += 1
                    continue
            else:
                fits = self.quadratic_fits(self.width, bit, failure / (6 * len(self.columns)), rng)
            self.reads['quadratic candidates'] += len(fits)
            for row in fits:
                dual = {}
                def signed_slice(y, x):
                    if y not in dual:
                        dual[y] = row.dual(y)
                    return dual[y] * self.tables.sign(True, y, x)
                xs = range(self.size) if self.size <= draws else (rng.randrange(self.size) for _ in range(draws))
                for x in xs:
                    found = list_scalar(self.width, lambda y, _: signed_slice(y, x), tau / 2,
                                        failure / (4 * draws * len(self.columns) * len(fits)), rng, exact=True)
                    offsets.update(row.shift(t) for t in found)
                    self.reads['first-sign slices for offsets'] += 1
        return offsets

    def regular_offsets(self, rho, cut, failure, rng):
        draws = ceil(16 * log(4 / (rho * failure)) / rho)
        row_cap = ceil(8 / cut**2)
        local = failure / (4 * draws * (1 + row_cap))
        ys = range(self.size) if self.size <= draws else (rng.randrange(self.size) for _ in range(draws))
        offsets = set()
        for y in ys:
            for u in self.first_row_hits(y, cut, local, rng):
                row = self.tables.row(False, u, cut / 2, cut / 8, local, rng)
                offsets.update(t ^ y for t, d in row.items() if abs(d) >= cut / 2)
        return offsets

    def high_rank_reports(self, b, rows, rho, beta, failure, rng):
        bound = 1 / beta
        accuracy = sqrt(rho) / 16
        row_fail = accuracy / (8 * bound)
        coeff_error = accuracy / (16 * ceil(8 / beta**2))
        direct_row_budget = ceil(32 * log(16 * (self.width + 1) / row_fail) / (beta / 2)**4)
        exact = self.size <= direct_row_budget

        def signal(u, random):
            row = self.forward.second(u, beta, coeff_error, row_fail, random)
            if exact:
                total = sum(d * self.tables.full_row(True, t ^ b).get(u, 0) for t, d in row.items())
            else:
                x = random.randrange(self.size)
                total = character(u, x) * sum(d * self.tables.sign(True, t ^ b, x) for t, d in row.items())
            return max(-bound, min(bound, total)) / bound

        floor = rho / (4 * bound**2)
        if exact:
            totals = defaultdict(float)
            spectrum = fwht(signal(u, rng) for u in range(self.size))
            for a, value in enumerate(spectrum):
                totals[image(a, rows)] += (value / self.size)**2
            self.reads['exact bounded-size high-rank lists'] += 1
            return [z for z, mass in totals.items() if mass >= floor]
        def pair(shift, random):
            u = random.randrange(self.size)
            return signal(u, random) * signal(u ^ shift, random)
        self.reads['sampled high-rank lists'] += 1
        return heavy_cosets(rows, float(floor), float(failure), pair, rng)

    def labels(self, projection, rho, q, regular_incidence, rng, *, failure=Fraction(1,32)):
        if not 0 < rho <= 1 or not 0 < failure < 1 or min(q, regular_incidence) < 0:
            raise ValueError('expected a positive probability and nonnegative column bounds')
        if q and self.width % 2:
            raise ValueError('nondegenerate binary quadratics on the exceptional rows require even width')
        self.columns = ()
        offsets = set()
        if q:
            theta = rho / ((4 if regular_incidence else 1) * q)
            offsets.update(self.exceptional_offsets(theta, failure / 3, rng))
        if regular_incidence:
            cut = sqrt(rho / regular_incidence) / 16
            offsets.update(self.regular_offsets(rho, cut, failure / 3, rng))
        answers = set()
        for b in sorted(offsets):
            rows, offset = projection(b)
            if any(r < 0 or r >= self.size for r in rows) or not 0 <= offset < 1 << len(rows):
                raise ValueError('the projected register exceeds the declared width')
            basis = row_basis(image(1 << i, rows) for i in range(self.width))
            if not basis or (1 << len(basis)) <= 16 * q / rho:
                reports = [0]
                for direction in basis:
                    reports += [z ^ direction for z in reports]
                self.reads['small-rank images'] += 1
            elif regular_incidence:
                reports = self.high_rank_reports(b, rows, rho, cut, failure / (3 * len(offsets)), rng)
            else:
                reports = []
            answers.update((offset ^ z, b) for z in reports)
        return answers
