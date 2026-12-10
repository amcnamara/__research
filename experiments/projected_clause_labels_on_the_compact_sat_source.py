"""Price and construct coherent clause labels for the compact folded SAT verifier."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

from balanced_pivot_degree_reduction import common_price
from minimizing_planar_fano_bands import Factor, band_minimum
from odd_right_labels_for_conditioned_folded_sat_queries import local_word
from opposed_endpoint_choices_on_compact_sat_stars import complete_printed_exterior


@cache
def gain_coefficients(noise=Fraction(0)):
    """Return H(0) and coefficients of H(0)-H(b) in b^2 through b^30."""
    noise = Fraction(noise)
    if not 0 <= noise <= 1:
        raise ValueError("the mean optional flip probability must be in [0,1]")
    c = (1-noise)/4
    slope, denominator = c.numerator, c.denominator
    table = {(0, 0): 1}
    # X+15-Y is Poisson binomial, with the same slope for every parameter.
    for intercept in [slope]*15 + [denominator-slope]*15:
        next_table = defaultdict(int)
        for (hits, degree), weight in table.items():
            next_table[hits, degree] += (denominator-intercept)*weight
            next_table[hits+1, degree] += intercept*weight
            next_table[hits, degree+1] -= slope*weight
            next_table[hits+1, degree+1] += slope*weight
        table = next_table
    absolute = [sum(abs(k-15)*table.get((k, j), 0) for k in range(31)) for j in range(31)]
    assert not any(absolute[1::2])
    scale = 60*denominator**30
    at_zero = common_price(15, c)
    assert c/2 - Fraction(absolute[0], scale) == at_zero
    return at_zero, tuple(Fraction(w, scale) for w in absolute[2::2])


def collision_limits(eta=Fraction(1, 2**25)):
    baseline, gain = gain_coefficients()
    # Bernstein coefficients of (H(0)-H(sqrt(z)))/z on [0,1].
    bernstein = [sum(gain[j]*Fraction(comb(i, j), comb(14, j)) for j in range(i+1))
                 for i in range(15)]
    assert all(a > b for a, b in zip(bernstein, bernstein[1:]))
    margin = baseline-Fraction(3, 32)
    necessary = (margin-55*eta-eta**2/(4*(1-eta)))/bernstein[0]
    sufficient = (margin+55*eta)/bernstein[-1]
    return necessary, sufficient, bernstein


@cache
def even_partitions(total, maximum):
    if not total:
        return ((),)
    return tuple((first,) + tail for first in range(1, min(total, maximum)+1)
                 for tail in even_partitions(total-first, first))


@cache
def rademacher_cumulant(half):
    return 1-sum(comb(2*half-1, 2*j-1)*rademacher_cumulant(j) for j in range(1, half))


def moment_terms(counts, half):
    if len(counts) != 3 or any(n < 0 for n in counts) or not sum(counts):
        raise ValueError("supply the counts of sites with 0, 1 and 2 minority occurrences")
    if half < 1:
        raise ValueError("the moment order must be positive")
    for parts in even_partitions(half, half):
        multiplicities = Counter(parts)
        coefficient = factorial(2*half) // prod(factorial(2*j)**v*factorial(v)
                                                for j, v in multiplicities.items())
        coefficient *= prod(rademacher_cumulant(j)**v for j, v in multiplicities.items())
        # One coordinate's sum of powers. Distinct tagged copies are independent.
        numer = sum(n*prod((i**(2*j)+(5-i)**(2*j))**v for j, v in multiplicities.items())
                    for i, n in enumerate(counts))
        yield coefficient, Fraction(numer, sum(counts)*5**(2*half))


def profile_moment(counts, repetitions, half):
    """Average b^(2*half) over uniform left questions and their independent truth bits."""
    if repetitions < 1:
        raise ValueError("the repetition count must be positive")
    return sum(a*p**repetitions for a, p in moment_terms(counts, half))


def complete_tuple_price(counts, repetitions, noise=Fraction(0)):
    baseline, gain = gain_coefficients(noise)
    return baseline-sum(value*profile_moment(counts, repetitions, i)
                        for i, value in enumerate(gain, 1))


def power_enclosure(base, exponent, bits):
    """Enclose base^exponent with dyadic arithmetic and logarithmically many products."""
    if not 0 <= base <= 1 or exponent < 1 or bits < 1:
        raise ValueError("expected a probability, positive exponent and precision")
    scale = 1 << bits
    lo = hi = scale
    low = base.numerator*scale // base.denominator
    high = -(-base.numerator*scale // base.denominator)
    while exponent:
        if exponent & 1:
            lo, hi = lo*low//scale, -(-hi*high//scale)
        low, high = low*low//scale, -(-high*high//scale)
        exponent //= 2
    return Fraction(lo, scale), Fraction(hi, scale)


def tuple_price_enclosure(counts, repetitions, precision=45, noise=Fraction(0)):
    """Absolute enclosure for the full untrimmed price, including enormous fixed u."""
    if repetitions < 1 or precision < 1:
        raise ValueError("the repetition count and requested precision must be positive")
    baseline, gain = gain_coefficients(noise)
    terms = defaultdict(Fraction)
    for j, c in enumerate(gain, 1):
        for multiplier, p in moment_terms(counts, j):
            terms[p] -= c*multiplier
    weight = sum(map(abs, terms.values()))
    mass = -(-weight.numerator // weight.denominator)
    bits = precision + mass.bit_length() + repetitions.bit_length() + 3
    lo = hi = baseline
    for p, coef in terms.items():
        left, right = power_enclosure(p, repetitions, bits)
        lo += min(coef*left, coef*right)
        hi += max(coef*left, coef*right)
    assert hi-lo <= Fraction(1, 1 << precision)
    return lo, hi


class ClauseLabelSource:
    def __init__(self, rows):
        self.rows = tuple(map(tuple, rows))
        self.weights = Counter()
        degree = Counter()
        forbidden = defaultdict(set)
        for row in self.rows:
            scope = tuple(sorted(map(abs, row)))
            if len(scope) != 3 or len(set(scope)) != 3 or not scope[0]:
                raise ValueError("expected three different nonzero names per clause")
            self.weights[scope] += 1
            degree.update(scope)
            forbidden[scope].add(local_word(scope, {abs(v): int(v < 0) for v in row}))
        if not degree or set(degree.values()) != {5}:
            raise ValueError("the outer experiment requires five occurrences per site")
        self.sites = tuple(sorted(degree))
        self.allowed = {s: sorted(set(range(8))-corners) for s, corners in forbidden.items()}

    def nearest_labels(self, word):
        if set(word) != set(self.sites) or any(bit not in (0, 1) for bit in word.values()):
            raise ValueError("supply one Boolean bit at each original site")
        result = {}
        for scope, allowed in self.allowed.items():
            target = local_word(scope, word)
            result[scope] = min(allowed, key=lambda label: ((target ^ label).bit_count(), label))
        return result

    def consensus(self, labels):
        ones = Counter()
        if labels.keys() != self.weights.keys():
            raise ValueError("supply one common satisfying label on every old scope")
        for scope, label in labels.items():
            if label not in self.allowed[scope]:
                raise ValueError("a local label violates an occurrence on its scope")
            for j, v in enumerate(scope):
                ones[v] += self.weights[scope] * ((label >> j) & 1)
        word = {v: int(ones[v] >= 3) for v in self.sites}
        hist = Counter(min(ones[v], 5-ones[v]) for v in self.sites)
        loss = sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in self.rows)
        return tuple(hist[i] for i in range(3)), word, loss

    def planar_labels(self, period):
        """Read the signed rows and minimize the distance to a common allowed corner in bands."""
        tables = {}
        for i, (scope, allowed) in enumerate(self.allowed.items()):
            costs = {}
            for bits in product(range(2), repeat=3):
                target = sum(x << j for j, x in enumerate(bits))
                costs[bits] = self.weights[scope]*min((target ^ x).bit_count() for x in allowed)
            tables[-i-1] = Factor(scope, costs)
        word, report = band_minimum(tables, period)
        return self.nearest_labels(word), word, report


def complete_from_local_labels(printed, labels, addresses, *, fresh_true_literals=()):
    return complete_from_tuple_points(printed, lambda scopes: tuple(labels[s] for s in scopes),
                                      addresses, fresh_true_literals=fresh_true_literals)


def complete_from_tuple_points(printed, point, addresses, *, fresh_true_literals=()):
    """Map public compiler addresses to raw bits and score the full emitted native word.

    The scope list uses the compiler's order of tagged blocks. A fresh exterior site has
    address None. For inherited sites the address stores that list, its canonical mask,
    and the switch on the received name. The sign of a row is already in the print.
    The compiler may designate a signed fresh leaf to satisfy each joining or padding row.
    """
    exterior = {}
    for site, address in addresses.items():
        if address is None:
            exterior[site] = 0
            continue
        scopes, mask, switch = address
        index = sum(label << (3*i) for i, label in enumerate(point(scopes)))
        exterior[site] = ((mask >> index) & 1) ^ switch
    leaves = {}
    for lit in fresh_true_literals:
        site, bit = abs(lit), int(lit > 0)
        if site not in addresses or addresses[site] is not None or leaves.setdefault(site, bit) != bit:
            raise ValueError("expected compatible signed literals on fresh exterior sites")
    exterior.update(leaves)
    return complete_printed_exterior(printed, exterior)
