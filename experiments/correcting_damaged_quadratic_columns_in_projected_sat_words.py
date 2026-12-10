"""Acquire quadratic phase candidates from forward signs on an adversarially corrupted row."""
from fractions import Fraction
from itertools import combinations
from math import ceil, log

from finding_hidden_fourier_columns_in_projected_sat_words import HiddenColumnReader
from quantum_source_fingerprint import fwht
from reading_projected_phase_words_with_quadratic_collision_rows import QuadraticRow
from ternary_stars_binary_gauss import binary_phase


def interpolating_points(width):
    units = [1 << i for i in range(width)]
    return [0, *units, *(i | j for i, j in combinations(units, 2))]


def terms_from_values(values, width):
    units = [1 << i for i in range(width)]
    terms = {0} if values[0] else set()
    terms.update(i for i in units if values[i] ^ values[0])
    terms.update(i | j for i, j in combinations(units, 2)
                 if values[i | j] ^ values[i] ^ values[j] ^ values[0])
    return terms


def unique_fit(width, bit, radius, failure, rng):
    """Reed majority logic using random translated squares, then affine differences."""
    size = 1 << width
    slack = Fraction(1, 2) - 4 * radius
    points = interpolating_points(width)
    trials = ceil(log(2 * len(points) / failure) / (2 * slack**2))
    def majority(response):
        addresses = range(size) if size <= trials else (rng.randrange(size) for _ in range(trials))
        return 2 * sum(response(x) for x in addresses) > min(size, trials)
    terms = set()
    units = [1 << i for i in range(width)]
    for i, j in combinations(units, 2):
        if majority(lambda x: bit(x) ^ bit(x ^ i) ^ bit(x ^ j) ^ bit(x ^ i ^ j)):
            terms.add(i | j)
    quadratic = frozenset(terms)
    def affine(x):
        return bit(x) ^ binary_phase(quadratic, x)
    slopes = sum(i for i in units if majority(lambda x: affine(x) ^ affine(x ^ i)))
    terms.update(i for i in units if i & slopes)
    if majority(lambda x: affine(x) ^ ((slopes & x).bit_count() % 2)):
        terms.add(0)
    return terms


def affine_truth(width, slope, constant):
    word, length = int(constant), 1
    for i in range(width):
        high = word ^ ((1 << length) - 1) if slope & (1 << i) else word
        word |= high << length
        length *= 2
    return word


def quadratic_list(received, width, radius):
    """Specialize GKZ's global degree-reduction decoder to binary quadratic tables."""
    n = 1 << width
    if width == 0:
        return {received}
    half = n // 2
    halves = (received & ((1 << half) - 1), received >> half)
    candidates = set()
    budget = int(radius * n)
    for side, data in enumerate(halves):
        for fitted in quadratic_list(data, width - 1, radius):
            left_cost = (fitted ^ data).bit_count()
            residual = halves[1 - side] ^ fitted
            spectrum = fwht(1 - 2 * ((residual >> x) & 1) for x in range(half))
            for slope, coef in enumerate(spectrum):
                if left_cost + (half - abs(coef)) // 2 <= budget:
                    other = fitted ^ affine_truth(width - 1, slope, coef < 0)
                    pair = (other, fitted) if side else (fitted, other)
                    candidates.add(pair[0] | (pair[1] << half))
    return candidates


def lift_restrictions(width, bit, sites, local_radius):
    """Lift every locally fitted quadratic across the translated interpolation-point cosets."""
    points = interpolating_points(width)
    output = set()
    observations = {p: sum(int(bit(v ^ p)) << i for i, v in enumerate(sites)) for p in points}
    base = observations[0]
    for rest in quadratic_list(base, len(sites).bit_length() - 1, local_radius):
        values = {}
        for p, other in observations.items():
            residual = rest ^ other
            coefficients = fwht(1 - 2 * ((residual >> t) & 1) for t in range(len(sites)))
            strongest = max(coefficients, key=abs)
            if abs(strongest) <= len(sites) // 2:
                break
            values[p] = (rest & 1) ^ (strongest < 0)
        if len(values) == len(points):
            translated = terms_from_values(values, width)
            physical = {p: binary_phase(translated, sites[0] ^ p) for p in points}
            output.add(frozenset(terms_from_values(physical, width)))
    return output


def list_fits(width, bit, radius, failure, rng):
    """Correct the restrictions on a random affine space, then lift on its translated cosets."""
    slack = Fraction(1,4) - radius
    points = interpolating_points(width)
    sample_size = 1 << (ceil(16 * (1 + len(points)) / slack**2) - 1).bit_length()
    n = 1 << width
    if n <= sample_size:
        observed = sum(int(bit(t)) << t for t in range(n))
        return [terms_from_values({p: (val >> p) & 1 for p in points}, width)
                for val in sorted(quadratic_list(observed, width, radius))]
    output = set()
    local_radius = radius + slack / 2
    # Union bound over even all formal quadratics. There are 2^len(points) of them.
    rounds = ceil((len(points) + log(1 / failure, 2)) / 2)
    for _ in range(rounds):
        anchor = rng.randrange(n)
        sites = [anchor]
        while len(sites) < sample_size:
            direction = rng.randrange(n)
            sites += [v ^ direction for v in sites]
        output.update(lift_restrictions(width, bit, sites, local_radius))
    return list(output)


class CorruptedQuadraticFits:
    def __init__(self, radius):
        self.radius = Fraction(radius)
        if not 0 <= self.radius < Fraction(1, 4):
            raise ValueError('bounded local listing requires a radius strictly below one quarter')
        self.last = []

    def __call__(self, width, bit, failure, rng):
        # A radius can approach 1/8 exponentially fast while staying far from 1/4.
        # Use the list decoder unless the translated-majority vote has polynomial slack.
        if self.radius <= Fraction(width, 8 * (width + 1)):
            candidates = [unique_fit(width, bit, self.radius, failure, rng)]
        else:
            candidates = list_fits(width, bit, self.radius, failure, rng)
        rows = []
        for terms in candidates:
            try:
                rows.append(QuadraticRow(width, lambda x: binary_phase(terms, x)))
            except ValueError:
                continue
        self.last.append(tuple(frozenset(r.terms) for r in rows))
        return rows


def usable_margin(rho, residual, margin):
    gap = rho - residual - margin**2
    return gap >= 0 and gap**2 >= 4 * residual * margin**2


class DamagedColumnReader(HiddenColumnReader):
    def __init__(self, width, first_bit, second_bit, radius):
        self.fits = CorruptedQuadraticFits(radius)
        super().__init__(width, first_bit, second_bit, quadratic_fits=self.fits)

    def marginal_columns(self, theta, failure, rng):
        budget = ceil(8 * log(4 / failure) / theta**2)
        if self.size**2 > budget:
            return super().marginal_columns(theta, failure, rng)
        weights = [Fraction()] * self.size
        for y in range(self.size):
            for u, coeff in self.tables.full_row(True, y).items():
                weights[u] += coeff**2 / self.size
        self.reads['exact marginal with charged sign budget'] += self.size**2
        return tuple(u for u, weight in enumerate(weights) if weight >= theta / 2)

    def true_labels(self, projection, rho, residual, q, regular_incidence, rng, *, failure=Fraction(1,32), margin=None):
        rho, residual = Fraction(rho), Fraction(residual)
        if not 0 <= residual < rho <= 1:
            raise ValueError('the certified perpendicular error must be below the true heavy mass')
        if margin is None:
            margin = Fraction(1)
            while not usable_margin(rho, residual, margin):
                margin /= 2
        elif not 0 < margin <= 1 or not usable_margin(rho, residual, Fraction(margin)):
            raise ValueError('the chosen norm margin is too large for the true event')
        return self.labels(projection, margin**2, q, regular_incidence, rng, failure=failure)

    def coarsened_labels(self, projection, second_report, fiber_bound, rho, residual,
                         q, regular_incidence, rng, *, failure=Fraction(1, 32)):
        """List heavy reports when at most fiber_bound second outcomes give the same report."""
        if not isinstance(fiber_bound, int) or not 1 <= fiber_bound <= self.size:
            raise ValueError('the second-report fiber bound must lie in the address range')
        rho = Fraction(rho)
        if not 0 < rho <= 1:
            raise ValueError('the report threshold must be a positive probability')
        full = self.true_labels(projection, rho / fiber_bound, residual,
                                q, regular_incidence, rng, failure=failure)
        return {(z, second_report(b)) for z, b in full}
