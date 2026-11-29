"""Use one private frame and frozen syndrome estimates before the genuine online trial."""

from fractions import Fraction
from functools import cache

from calibrating_cold_sat_masks_with_minimal_independent_lists import calibration_blueprint
from calibrating_signed_offsets_for_a_cold_sat_prefix import _majority
from cold_parity_prefixes_on_hidden_signed_ladders import online_cold_trial
from overlapping_matching_error_patches import indices


def calibrated_stream_trial(rows, target, sites, triangle_bit, prefix_bit, rng):
    """Return the true online +/-1 decision score, with zero on an online degree skip.

    Rows use bit positions below sites. The auxiliary bit sees two zero-labeled
    rows and a mark. The final bit sees only its rephased prefix and its mark.
    Each independent decision trial draws a new frame and new samples.
    """
    rows = tuple(rows)
    if sites < 90 or not 0 <= target < 1 << len(rows) or len(rows) < (26*sites+24)//25:
        raise ValueError("expected at least 90 sites and enough signed rows for the online draw")
    plan = calibration_blueprint(rows, (1 << sites)-1)
    perm = list(range(sites))
    rng.shuffle(perm)

    @cache
    def named(mask):
        return sum(1 << perm[j] for j in indices(mask))

    measured = {}
    weight = Fraction(1, 256)
    for probe in sorted(set().union(*plan.values())):
        one, two, marked = (named(mask) for mask in probe)
        # The circuit roles are chosen before the permutation of the names.
        prior = ((one, 0), (two, 0))
        measured[probe] = _majority(triangle_bit, prior, marked, weight, rng, 257)
    corrections = {mask: sum(measured[c] for c in recipe)%2 for mask, recipe in plan.items()}

    def read(previous, marked):
        prior = tuple((named(mask), rhs ^ corrections[mask]) for mask, rhs in previous)
        return prefix_bit(prior, named(marked), weight, rng) ^ corrections[marked]

    return online_cold_trial(rows, target, sites, rng, read)
