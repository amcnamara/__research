"""Rational bounds for the acquired diagonal character on the original b=25 noise schedule."""

from fractions import Fraction
from math import ceil, comb, isqrt

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


LEVELS = 1 << 25
FIRST_EXPONENT = 25
EXPONENT_STEP = 1810
ALPHA_LO = Fraction(1_403_677, 1_000_000)
ALPHA_HI = Fraction(1_403_678, 1_000_000)
CUTOFF = Fraction(45, 16)
PASS_END = 41_882_900_000
FAIL_START = 41_917_500_000
ALL_HOT = 100_000_000_000


def minority_word(rows):
    """Return the complement of the old signed literal majority."""
    return {site: 1-bit for site, bit in majority_word(rows).items()}


def numbered_fixed_exterior_pair(printed, exterior):
    """Optimize both orientations of the supplied physical exterior on the received clauses."""
    printed = tuple(map(tuple, printed))
    source, decorated = record_from_native(printed)
    names = {abs(v) for row in source.rows for v in row[1:]}
    if exterior.keys() != names or any(bit not in (0, 1) for bit in exterior.values()):
        raise ValueError("supply one Boolean value for every received exterior site")
    stars = {s.pivot: source.rows[30*i:30*i+30] for i, s in enumerate(source.stars)}
    physical = {abs(v): abs(v) for row in printed for v in row}
    return tuple(complete_literal_word(printed, source.rows, decorated, physical, stars,
                                       {v: bit ^ flip for v, bit in exterior.items()})
                 for flip in (0, 1))


def optimal_bank_price(first, second):
    """Expected smaller critical count in two independent 15-slot banks."""
    def tails(probability):
        atoms = [comb(15, i)*probability**i*(1-probability)**(15-i) for i in range(16)]
        return [sum(atoms[i:]) for i in range(1, 16)]
    return sum(a*b for a, b in zip(tails(first), tails(second), strict=True))


def reference_price(quiet):
    return optimal_bank_price((1-quiet)/4, (1+quiet)/4)


def quiet_fraction_at(log_size):
    first_quiet = ceil(Fraction(log_size-FIRST_EXPONENT, EXPONENT_STEP))
    return Fraction(LEVELS-min(LEVELS, max(0, first_quiet)), LEVELS)


def quiet_interval(mean_failed):
    return quiet_fraction_at(ALPHA_HI*mean_failed), quiet_fraction_at(ALPHA_LO*mean_failed)


def phase_and_print_error(epsilon=Fraction(1, 2**40), *, acquired=True):
    # Under the fixed complete-inverse precision, the endpoint error decreases for u >= 12.
    delta = Fraction(1, LEVELS)
    slot_error = 36*(15*delta)**12 + Fraction(36, 16)*Fraction(3, 35)**12
    assert slot_error < Fraction(1, 10**10)
    signed_tv = 3*epsilon + 5*epsilon/(1-epsilon)
    return 30*slot_error*acquired + 915*signed_tv + 15*epsilon


def price_error(mean_low, mean_high, *, log_upper=ALPHA_HI, epsilon=Fraction(1, 2**40), acquired=True):
    """Uniform per-pivot bound over the specified interval of mean failed clauses."""
    if not 0 < mean_low <= mean_high:
        raise ValueError("a positive ordered interval of mean clause counts is required")
    root_upper = isqrt(ceil(mean_high))+1
    attenuation_error = (Fraction(1200, 1)/mean_low**2
                         + (6+(log_upper*root_upper+1)/EXPONENT_STEP)/LEVELS)
    return Fraction(15, 2)*attenuation_error + phase_and_print_error(epsilon, acquired=acquired)


def all_hot_error(mean_low):
    if ALPHA_LO*mean_low/2 <= FIRST_EXPONENT+EXPONENT_STEP*(LEVELS-1):
        raise ValueError("the half-mean threshold has not passed the entire schedule")
    attenuation_error = Fraction(1200, 1)/mean_low**2 + Fraction(4, mean_low) + Fraction(5, LEVELS)
    return Fraction(15, 2)*attenuation_error + phase_and_print_error()


def signed_cycle(parts, positives, center):
    """A connected proper-five signed source with the specified fixed center loss."""
    if parts < 9 or center not in ("minority", "majority"):
        raise ValueError("choose at least nine sites per part and a named signed center")
    limit = (5 if center == "minority" else 2)*parts
    if not 0 <= positives <= limit:
        raise ValueError("the requested signing has too many positive rows")
    rows = []
    for shift in range(5):
        for i in range(parts):
            row = [i+1, parts+(i+shift) % parts+1, 2*parts+(i+2*shift) % parts+1]
            if len(rows) >= positives:
                if center == "minority":
                    axis = (0, 0, 1, 1, 2)[shift]
                    row[axis] = -row[axis]
                else:
                    row = [-v for v in row]
            rows.append(tuple(row))
    return rows
