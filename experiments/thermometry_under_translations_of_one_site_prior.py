"""Estimate an included-row temperature integral through translations of one fixed site law."""

from fractions import Fraction
from math import ceil, log

from included_rows_at_one_common_sat_temperature import GRID_SIZE, grid_weight, included_row_trial
from synthesizing_pauli_clause_updates import parity


def translated_frame(rows, variables, rng):
    """The extra site translation is drawn after the caller has fixed the physical carrier."""
    gauge = rng.getrandbits(variables)
    return sum(parity(mask & gauge) << i for i, mask in enumerate(rows))


def translated_included_row_trial(rows, target, variables, rng, bind, flip=Fraction(0)):
    """Bind the received carrier once before drawing its extra translation.

    The reader returns the failure of the selected translated sign at the supplied weight.
    The thermodynamic theorem specifies the common-prior promise on this response law.
    """
    def query(records, address, weight):
        read = bind(records)
        toggles = translated_frame([mask for mask, _ in records], variables, rng)
        return read(toggles, address, weight)
    return included_row_trial(rows, target, variables, rng, query, flip)


def frame_mean(rows, toggles, trials, rng, read):
    """Read the selected translated failure. The bound reader retains one common hot prior."""
    if trials < 1:
        raise ValueError("a frame requires at least one observation")
    if not rows:
        return 0.0
    total = 0.0
    for _ in range(trials):
        address = rng.randrange(len(rows))
        weight = grid_weight(rng.randrange(GRID_SIZE))
        value = read(toggles, address, weight)
        if not 0 <= value <= 1:
            raise ValueError("the normalized response must be a probability or a bit")
        total += float(value)
    return total / trials


def translation_budget(collision_bound, sampling_error, failure):
    """Allocate independent frames and enough bounded observations in each frame."""
    if not isinstance(collision_bound, int) or collision_bound < 1:
        raise ValueError("use a positive integer upper bound on the hot second moment")
    if not 0 < sampling_error < 1 or not 0 < failure < 1:
        raise ValueError("sampling accuracy and failure probability must be between zero and one")
    fraction = Fraction(1, 4 * collision_bound)
    frames = ceil(128 * log(4 / failure) / fraction)
    per_frame = ceil(log(4 * frames / failure) / (2 * sampling_error**2))
    rank = ceil(fraction * frames / 2)
    return frames, per_frame, rank


def translated_thermal_estimate(rows, variables, collision_bound, sampling_error, failure, rng, read):
    """Use a lower order statistic robust to a small fraction of erroneous translated frames."""
    if not rows:
        return 0.0
    if variables < 1 or any(mask <= 0 or mask.bit_length() > variables for mask in rows):
        raise ValueError("a translated row needs a nonempty support on the given site names")
    frames, trials, rank = translation_budget(collision_bound, sampling_error, failure)
    scores = [frame_mean(rows, translated_frame(rows, variables, rng), trials, rng, read)
              for _ in range(frames)]
    return sorted(scores)[rank - 1]
