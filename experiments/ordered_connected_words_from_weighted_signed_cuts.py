"""Select a directly verified pair over signed quotients of an ordered native SAT print."""

from dataclasses import dataclass
from math import isqrt

from measured_cuts_on_the_numbered_folded_sat_quotient import fit_measured_cuts
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import (
    bank_counts, complete_literal_word, first_occurrence_frame, price_orientations,
)


@dataclass
class VerifiedPair:
    method: str
    block_length: int | None
    measured_errors: int | None
    charged_deletion: int | None
    costs: tuple
    words: tuple


def block_lengths(pivots):
    """Try sibling pairs first, then every remaining divisor of the displayed pivot count."""
    small = [d for d in range(1, isqrt(pivots)+1) if pivots % d == 0]
    return sorted(set(small) | {pivots//d for d in small}, key=lambda d: (d != 2, -d))


def verified_ordered_cut_pair(printed, *, use_all_banks=True, state_power=3, fit_counts=fit_measured_cuts,
                              larger_loss_first=False, bank_fits=None):
    """Use only the original private numbering. Every returned bit is literally scored."""
    if type(state_power) is not int or state_power < 1:
        raise ValueError("expected a positive enumeration exponent")
    printed = tuple(tuple(row) for row in printed)
    source, decorated = record_from_native(printed)
    stars = {star.pivot: source.rows[30*j:30*(j+1)] for j, star in enumerate(source.stars)}
    names = sorted({abs(v) for row in source.rows for v in row[1:]})
    identity = {abs(v): abs(v) for clause in printed for v in clause}
    limit = state_power * (len(stars).bit_length() - 1)

    def complete(exterior, method, length=None, errors=None, deletion=None):
        results = [complete_literal_word(printed, source.rows, decorated, identity, stars,
                                         {v: bit ^ flip for v, bit in exterior.items()})
                   for flip in (0, 1)]
        return VerifiedPair(method, length, errors, deletion,
                            tuple(value for _,value in results), tuple(word for word,_ in results))

    def loss_key(pair):
        total, larger = sum(pair.costs), max(pair.costs)
        return (larger, total) if larger_loss_first else (total, larger)

    best = complete(dict.fromkeys(names, 0), "constant exterior")
    if sum(best.costs) == 0:
        return best
    for length, quotient in full_block_quotients(source, block_lengths(len(stars))):
        candidate_coords = quotient.coordinates
        for all_pairs in ((False, True) if use_all_banks else (False,)):
            if all_pairs:
                shifts = first_occurrence_frame(stars, candidate_coords)
                coords = {v: (site, phase ^ shifts.get(site, 0))
                          for v, (site, phase) in candidate_coords.items()}
            else:
                coords = candidate_coords
            counts = dict(sorted(bank_counts(stars, coords, all_pairs).items()))
            if bank_fits is None:
                method = "full signed banks" if all_pairs else "cyclic marks"
                candidates = ((method, fit_counts(counts, limit)),)
            else:
                candidates = bank_fits(counts, limit, stars, coords, all_pairs)
            for method, fit in candidates:
                if all_pairs:
                    priced = price_orientations(counts, fit.pieces, fit.word)
                    types, errors = priced.word, priced.loss
                else:
                    types, errors = fit.word, fit.measured_loss
                exterior = {v: types.get(coords[v][0], 0) ^ coords[v][1] for v in names}
                candidate = complete(exterior, method, length, errors, fit.cut_weight + fit.excluded_weight)
                if loss_key(candidate) < loss_key(best):
                    best = candidate
                if sum(best.costs) == 0:
                    return best
    return best
