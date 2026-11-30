"""Find and backtrace one balancing exterior type without the replication length."""

from dataclasses import dataclass

from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from one_site_deletion_on_received_signed_sat_pairs import balancing_site, shared_pivots_after_deletion
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word


@dataclass
class CloudTrial:
    length: int
    type_count: int
    cycle: tuple
    removed_type: int | None
    removed_sites: tuple
    words: tuple


def numbered_cloud_trials(printed):
    """Try every received divisor in increasing order and score both words on the given print."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    physical = {abs(v):abs(v) for row in printed for v in row}
    exterior = {abs(v) for _,a,b in source.rows for v in (a,b)}
    for length, quotient in full_block_quotients(source,sorted(block_lengths(len(source.stars)))):
        found = balancing_site((a,b) for _,a,b in quotient.rows)
        coordinate = quotient.coordinates
        type_count = len({coordinate[v][0] for v in exterior})
        if found.exterior is None:
            yield CloudTrial(length,type_count,found.cycle,None,(),())
            continue
        pivots = shared_pivots_after_deletion(quotient.rows,found)
        removed = tuple(sorted(v for v in exterior if coordinate[v][0]==found.site))
        words = []
        for flip in (0,1):
            typed = {v:bit^flip for v,bit in found.exterior.items()} | pivots
            raw = quotient.lift_word(typed)
            if any(all(raw[abs(v)]==(v<0) for v in row) for row in source.rows):
                raise ArithmeticError("a checked quotient changed a literal source row")
            full,_ = lift_literal_word(printed,source.rows,decorated,physical,raw,0)
            words.append(full)
        yield CloudTrial(length,type_count,found.cycle,found.site,removed,tuple(words))


def first_balancing_cloud_pair(printed):
    """Return the first verified pair or None when the received divisor list is exhausted."""
    return next((trial for trial in numbered_cloud_trials(printed) if trial.words),None)
