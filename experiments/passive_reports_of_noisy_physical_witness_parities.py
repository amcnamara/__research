"""Classical sample conversions for noisy numerical reports of one recoded physical parity."""

from dataclasses import dataclass
from fractions import Fraction
from math import comb

from affine_selector_fourier_groups import affine_space


def coin(rng, probability):
    probability = Fraction(probability)
    if not 0 <= probability <= 1:
        raise ValueError("invalid coin probability")
    return int(rng.randrange(probability.denominator) < probability.numerator)


def burst_parameters(p, copies):
    """Probability of a unanimous burst and its conditional error."""
    p = Fraction(p)
    if not 0 <= p < Fraction(1, 2) or copies < 1:
        raise ValueError("expected error below one half and a positive number of readings")
    unanimous = (1-p)**copies + p**copies
    return unanimous, p**copies / unanimous


def extra_noise(source, target):
    source, target = Fraction(source), Fraction(target)
    if not 0 <= source < Fraction(1, 2) or not source <= target <= Fraction(1, 2):
        raise ValueError("cannot obtain this channel by adding independent flips")
    return (target-source) / (1-2*source)


def burst_orbit(p, copies, pattern):
    """Choose the more likely word around zero in a complement pair, and its orientation error."""
    p = Fraction(p)
    if copies < 1 or not 0 <= p < Fraction(1, 2):
        raise ValueError("invalid burst experiment")
    full = (1 << copies)-1
    if not 0 <= pattern <= full:
        raise ValueError("invalid burst pattern")
    opposite = pattern ^ full
    canonical = min((pattern, opposite), key=lambda v: (v.bit_count(), v))
    weight = canonical.bit_count()
    direct = p**weight * (1-p)**(copies-weight)
    flipped = p**(copies-weight) * (1-p)**weight
    if direct+flipped == 0:
        raise ValueError("the selected complement pair has zero probability")
    return canonical, flipped / (direct+flipped)


def burst_from_cleaner_label(label, p, copies, rng):
    """One BSC(p_copies) label generates the entire vector of independent BSC(p) readings."""
    p = Fraction(p)
    _, cleaner = burst_parameters(p, copies)
    error_pattern = sum(coin(rng, p) << j for j in range(copies))
    canonical, conditional = burst_orbit(p, copies, error_pattern)
    orientation = label ^ coin(rng, extra_noise(cleaner, conditional))
    return canonical ^ (((1 << copies)-1) if orientation else 0)


def numeral(levels, sign, offset, bit):
    return levels[(offset+sign*bit) % 3]


def observed_bit(levels, sign, offset, value):
    digit = levels.index(value)
    bit = (sign*(digit-offset)) % 3
    if bit > 1:
        raise ValueError("a single binary parity can report only two of the three levels")
    return bit


def affine_sample(n, sample, rng):
    """The high bit of a public packed direction is its independent constant coefficient."""
    u, label = sample()
    k = rng.getrandbits(1)
    return u | (k << n), label ^ k


def original_example(n, affine_row, label):
    return affine_row & ((1 << n)-1), label ^ (affine_row >> n)


def one_report(n, sample, levels, rng):
    row, bit = affine_sample(n, sample, rng)
    sign, offset = 1+rng.randrange(2), rng.randrange(3)
    return row, sign, offset, numeral(levels, sign, offset, bit)


@dataclass(frozen=True)
class QueryPair:
    row: int
    test: int
    active: int
    sign: int
    offset: int

    @property
    def second_row(self):
        return self.row ^ (self.test if self.active else 0)


def guarded_report(n, sample, rng):
    """One random tested affine row; the comparator reports equality whenever the shift is off."""
    test, label = affine_sample(n, sample, rng)
    pair = QueryPair(rng.getrandbits(n+1), test, rng.getrandbits(1), 1+rng.randrange(2), rng.randrange(3))
    return pair, pair.active * label


def informative_difference(n, pair, different):
    return original_example(n, pair.test, different) if pair.active else None


def two_reports(n, cleaner_sample, p, levels, rng):
    """Simulate both fresh numerical replies from at most two iid samples at the agreement error."""
    _, cleaner = burst_parameters(p, 2)
    row, first = affine_sample(n, cleaner_sample, rng)
    active = rng.getrandbits(1)
    if active:
        second_row, second = affine_sample(n, cleaner_sample, rng)
        test = row ^ second_row
        noise = extra_noise(cleaner, Fraction(p))
        first ^= coin(rng, noise)
        second ^= coin(rng, noise)
    else:
        test = rng.getrandbits(n+1)
        burst = burst_from_cleaner_label(first, p, 2, rng)
        first, second = burst & 1, burst >> 1
    sign, offset = 1+rng.randrange(2), rng.randrange(3)
    pair = QueryPair(row, test, active, sign, offset)
    return pair, numeral(levels, sign, offset, first), numeral(levels, sign, offset, second)


def agreeing_example(n, pair, first, second, levels):
    if pair.active or first != second:
        return None
    bit = observed_bit(levels, pair.sign, pair.offset, first)
    return original_example(n, pair.row, bit)


def unique_linear_word(n, examples):
    space = affine_space(n, examples)
    if space is None or space[0] != 0:
        return None
    return sum(v << i for i, v in enumerate(space[1]))


def solve_direction_bursts(n, labeled_burst):
    """Recover from one observed majority at each supplied random direction and full column rank."""
    equations = []
    for row, pattern, copies in labeled_burst:
        votes = pattern.bit_count()
        if 2*votes == copies:
            continue
        equations.append((row, int(2*votes > copies)))
    return unique_linear_word(n, equations)


def basis_word_success(n, copies, p):
    """Exact optimal one-word probability with independent reads at the n rows of a basis."""
    p = Fraction(p)
    if n < 1 or copies < 1 or not 0 <= p < Fraction(1, 2):
        raise ValueError("invalid basis experiment")
    error = Fraction(0)
    for count in range((copies+1)//2, copies+1):
        mass = comb(copies, count) * p**count * (1-p)**(copies-count)
        error += mass/2 if 2*count == copies else mass
    return (1-error)**n


def chosen_guarded_word(n, report, samples_per_bit):
    """Use fresh guarded comparisons at a predetermined list of coordinate directions."""
    recovered = 0
    for j in range(n):
        total = 0
        for _ in range(samples_per_bit):
            active, value = report(1 << j)
            if active:
                total += 1 if value else -1
        if total == 0:
            return None
        if total > 0:
            recovered |= 1 << j
    return recovered


def screen_candidate(candidate, eta, examples):
    """Estimate equality to the hidden word using a fresh measured holdout batch."""
    threshold = Fraction(1, 2) + (1-2*Fraction(eta))/4
    hits = count = 0
    for row, label in examples:
        hits += (row & candidate).bit_count() % 2 == label
        count += 1
    if not count:
        raise ValueError("a nonempty holdout batch is required")
    return hits > count*threshold
