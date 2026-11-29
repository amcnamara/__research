"""Finite full reverse-moment bounds for an integer edit cap on a stitched Fano ring."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb, isqrt, lcm

from optimal_cutoff_distances_on_fano_blocks import OPTIMAL, TAIL_COMPETITOR
from reverse_cutoff_transport_on_fano_blocks import GOOD, ONE, disintegrate, dyadic_ratio
from signed_distance_of_the_thermal_fano_words import cutoff_sets, distances
from stitched_fano_source_transfer import StitchedSourceLaw, at_scale, fano_source
from thermal_distance_on_the_stitched_fano_cycle import (
    Bounds, Perron, constant, dot, floor_log2, normalise, sum_matrix)


THIRDS = tuple(min(3*d, 3*x.bit_count()-2) for x, d in enumerate(distances(GOOD)))
RATIO_ENDPOINTS = ((258, 262), (237, 243))
GRID = 1 << 16


@cache
def cutoff_histograms():
    scopes, _ = fano_source()
    counts = Counter()
    for mask, size in cutoff_sets(scopes):
        hist = Counter(THIRDS[x] for x in range(128) if mask >> x & 1)
        counts[tuple(sorted((k, F(n, size)) for k, n in hist.items()))] += 1
    return counts


def directed_fraction(x, ar):
    """Directed relative rounding of a nonnegative rational."""
    if not x:
        return 0, 0
    e = floor_log2(x)+1-ar.precision
    n, d = x.numerator, x.denominator
    if e < 0:
        n <<= -e
    else:
        d <<= e
    return ar.trim((n+d-1)//d if ar.upward else n//d, e)


def product(a, b, ar):
    return [[ar.total(ar.times(a[i][k], b[k][j]) for k in range(2))
             for j in range(2)] for i in range(2)]


def matrix_power(matrix, n, ar):
    result = [[(1, 0), (0, 0)], [(0, 0), (1, 0)]]
    while n:
        if n & 1:
            result = product(result, matrix, ar)
        n >>= 1
        if n:
            matrix = product(matrix, matrix, ar)
    return result


def trace(matrix, ar):
    return ar.total(matrix[i][i] for i in range(2))


def preferred_joint(h, ratio, b):
    """Nominal joint mass of each preferred target and cutoff input at a fixed prefix ratio."""
    weights = [F(0)]*128
    for y in GOOD:
        if y in ONE:
            weights[y] = ratio if b else ratio*F(h[2], h[1])
        elif b:
            weights[y] = F(h[2], h[3]) if y == 58 else F(h[0], h[1])
        else:
            weights[y] = F(1)
    _, _, components = disintegrate(weights, b)
    denominator = sum(weights)
    result = {}
    for y in GOOD:
        row = defaultdict(F)
        for policy, mass in components:
            if mass:
                for x, joint in policy.joint.get(y, {}).items():
                    row[x] += mass*joint/denominator
        assert sum(row.values()) == weights[y]/denominator
        result[y] = dict(row)
    return result


def conditional_costs(h, ratio, b):
    result = {}
    for y, row in preferred_joint(h, ratio, b).items():
        total = sum(row.values())
        pmf = [F(0)]*4
        for x, mass in row.items():
            pmf[(x ^ y).bit_count()] += mass/total
        result[y] = pmf
    return result


def upper_cost_laws(h, decorated):
    """Integer PMFs stochastically dominating each preferred posterior in the ring."""
    laws = {}
    for b in range(2):
        bounds = [conditional_costs(h, F(r, 1000), b) for r in RATIO_ENDPOINTS[decorated]]
        for y in GOOD:
            cdf = [0]
            for k in range(3):
                lower = min(sum(endpoint[y][:k+1]) for endpoint in bounds)-F(1, 1 << 56)
                cdf.append(int(lower*GRID))
            cdf.append(GRID)
            mass = tuple(high-low for low, high in zip(cdf, cdf[1:]))
            assert min(mass) > 0 and all(mass[j]**2 >= mass[j-1]*mass[j+1] for j in (1, 2))
            laws[y, b] = mass
    return laws


def grouped_cells(family, engine, keys):
    grouped = {}
    for i in range(2):
        for b in range(2):
            groups = defaultdict(list)
            for y in family.words[i]:
                groups[keys(y, b)].append(engine.cell[y, b])
            grouped[i, b] = {k: engine.math.total(v) for k, v in groups.items()}
    return grouped


def weight_matrix(groups, factors, ar):
    values = {k: directed_fraction(v, ar) for k, v in factors.items()}
    return [[ar.total(ar.times(v, values[k]) for k, v in groups[i, b].items())
             for b in range(2)] for i in range(2)]


def cap_probability(weights, count, boundary, cap):
    """Exact rational lower tail of independent lattice costs and fair boundary bits."""
    coeff = [comb(7*boundary, j) for j in range(min(cap, 7*boundary)+1)]
    for _ in range(count):
        next_coeff = [0]*min(len(coeff)+len(weights)-1, cap+1)
        for k, w in enumerate(weights):
            for j in range(min(len(coeff), len(next_coeff)-k)):
                next_coeff[j+k] += coeff[j]*w
        coeff = next_coeff
    return F(sum(coeff), (1 << (7*boundary))*sum(weights)**count)


@cache
def adaptive_distance_tail(m, cap):
    """Integer recursion over the two undominated distance-to-seven actions."""
    if m < 0 or cap < 0:
        raise ValueError("nonnegative length and edit cap required")
    denominator = lcm(*(p.denominator for law in (OPTIMAL, TAIL_COMPETITOR) for p in law))
    actions = [[int(p*denominator) for p in law[:4]] for law in (OPTIMAL, TAIL_COMPETITOR)]
    previous, mass = [1], 1
    for j in range(1, m+1):
        last = min(3*j, cap)
        padded = [0, 0, 0]+previous+[mass]*max(0, last+1-len(previous))
        previous = [max(sum(w*padded[k+3-d] for d, w in enumerate(action)) for action in actions)
                    for k in range(last+1)]
        mass *= denominator
    return F(previous[-1], mass)


class FiniteFanoCosts:
    def __init__(self, decorated, precision=128):
        _, rows = fano_source()
        family = StitchedSourceLaw(rows, 1, decorated=decorated)
        self.lower, self.upper = family.bounds(precision)
        self.preferred = [[self.lower.math.total(self.lower.cell[y,b] for y in family.words[a] if y in GOOD)
                           for b in range(2)] for a in range(2)]
        self.laws = upper_cost_laws(family.h, decorated)
        self.signed = grouped_cells(family, self.lower, lambda y, b: THIRDS[y])
        self.posteriors = grouped_cells(family, self.upper, lambda y, b: self.laws.get((y, b)))
        cdf = [min(sum(v[:j]) for v in self.laws.values()) for j in range(5)]
        self.common = tuple(hi-lo for lo, hi in zip(cdf, cdf[1:]))

    def moment_lower(self, m, cap, z):
        """Universal R*C lower bound with rational z=exp(-s/3)."""
        if not (m >= 1 and 0 <= cap <= 7*m and 0 < z <= 1):
            raise ValueError("invalid ring, edit cap or tilt")
        lo, hi = self.lower, self.upper
        powers = {k: z**k for k in set(THIRDS)}
        matrix = weight_matrix(self.signed, powers, lo.math)
        target = dyadic_ratio(trace(matrix_power(matrix, m, lo.math), lo.math),
                              trace(matrix_power(hi.matrix, m, hi.math), hi.math))
        cutoff = max(sum(q*powers[k]**2 for k, q in hist) for hist in cutoff_histograms())
        return max(F(1), target**2*z**(6*cap)/cutoff**m)

    def distance_event_lower(self, m, cap):
        lo, hi = self.lower, self.upper
        target = dyadic_ratio(trace(matrix_power(self.preferred, m, lo.math), lo.math),
                              trace(matrix_power(hi.matrix, m, hi.math), hi.math))
        return max(F(1), target**2/adaptive_distance_tail(m, cap))

    def convolution_upper(self, m, cap):
        # For m<=2^1000, (1+35*2^-20000)^m <= 1+2^-100.
        if not (1 <= m <= 1 << 1000 and 0 <= cap <= 7*m):
            raise ValueError("outside the finite convolution certificate")
        boundary = min(4, m)
        delivery = cap_probability(self.common, m-boundary, boundary, cap)
        return (1+F(1, 1 << 100))/delivery

    def transfer_upper(self, m, cap):
        """Average inverse delivery using a rational mesh in the log tilt."""
        if not (m >= 1 and 0 <= cap <= 7*m):
            raise ValueError("invalid ring or cap")
        boundary = min(4, m)
        normal = m-boundary
        if cap >= 3*normal+7*boundary:
            return F(1)
        lo, hi = self.lower, self.upper
        ar = hi.math
        initial = matrix_power(hi.matrix, boundary, ar)
        partition = trace(matrix_power(lo.matrix, m, lo.math), lo.math)
        types = set(self.laws.values())

        def weighted_term(z):
            pgf = {v: sum(w*z**k for k,w in enumerate(v)) for v in types}
            factors = {v: GRID/g for v,g in pgf.items()}
            factors[None] = 36
            matrix = weight_matrix(self.posteriors, factors, ar)
            native = trace(product(initial, matrix_power(matrix, normal, ar), ar), ar)
            value = z**cap*(2/(1+z))**(7*boundary)*dyadic_ratio(native, partition)
            max_mean = max(sum(k*w*z**k for k,w in enumerate(v))/g for v,g in pgf.items())
            return directed_fraction(value, ar), normal*max_mean+7*boundary*z/(1+z)

        if not cap:
            value, _ = weighted_term(F(0))
            return dyadic_ratio(value, (1, 0))
        squared_range = 9*normal+7*boundary
        radius = isqrt(squared_range)
        radius += radius*radius < squared_range
        mode_factor = min(3*normal+7*boundary+1, F(4*(2*radius+1), 3))
        steps = (radius+3)//4
        correction = 1/(1-F(squared_range, 32*steps**2))
        z, terms = F(1), []
        while True:
            value, max_mean = weighted_term(z)
            terms.append(value)
            if max_mean <= cap:
                break
            z *= F(steps, steps+1)
        return mode_factor*correction*dyadic_ratio(ar.total(terms), (1, 0))


def square_interval(lo, hi):
    return Bounds(0 if lo <= 0 <= hi else min(lo*lo, hi*hi), max(lo*lo, hi*hi))


def stationary_variances(decorated, precision=112):
    """Conditional edit noise, asymptotic variance of its mean, and the moderate-cost coefficient."""
    _, rows = fano_source()
    family = StitchedSourceLaw(rows, 1, decorated=decorated)
    engines = family.bounds(precision+32)
    matrix, scale = normalise(sum_matrix(family, engines, [1]*128), precision)
    perron = Perron(matrix, precision)
    ratio = perron.left[1]/perron.left[0]
    denominator = perron.eigenvalue*dot(perron.left, perron.right)
    noise = fluctuation = constant(0)
    error = F(1, 1 << 60)
    for b in range(2):
        limits = [conditional_costs(family.h, r, b) for r in (ratio.lo, ratio.hi)]
        for y in GOOD:
            cell = Bounds(*(F(at_scale(engine.cell[y,b], scale-precision, bool(up)), 1 << precision)
                            for up, engine in enumerate(engines)))
            a = (y >> 2) & 1
            prob = perron.left[a]*cell*perron.right[b]/denominator
            first, second = [], []
            for endpoint in limits:
                pmf = endpoint[y]
                first.append(sum(k*v for k, v in enumerate(pmf)))
                second.append(sum(k*k*v for k, v in enumerate(pmf)))
            low, high = min(first)-6*error, max(first)+6*error
            variance = Bounds(min(second)-14*error-high*high, max(second)+14*error-low*low)
            # The Poisson difference and the stationary shift from 21/16 together cost <=28 xi.
            fluctuation += prob*square_interval(low-F(21,16)-error, high-F(21,16)+error)
            noise += prob*variance
    noise = Bounds(noise.lo, noise.hi+error)
    fluctuation = Bounds(fluctuation.lo, fluctuation.hi+error)
    assert 0 < fluctuation.lo <= fluctuation.hi < noise.lo
    coefficient = Bounds(1/(2*(noise.hi-fluctuation.lo)), 1/(2*(noise.lo-fluctuation.hi)))
    return noise, fluctuation, coefficient
