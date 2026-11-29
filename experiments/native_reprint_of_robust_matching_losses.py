"""One four-sign reprint of each parity row, with the original positive native weights."""

from boolean_gates_in_four_lift_matchings import EVEN
from equality_sign_queries import rank
from parity_scores_at_five_row_junctions import thermal_table
from robust_matching_repairs_on_four_row_lifts import RAW_TABLES, twin_pairs
from signed_pair_summaries_on_affine_sat import clauses_for


def raw_parity_rows(lift):
    for key, rhs in lift.base:
        for t in EVEN:
            sites = tuple(1 + 2*f + ((t >> j) & 1) for j, f in enumerate(key))
            yield sites, (rhs >> t) & 1


def reprinted_clauses(lift):
    for sites, charge in raw_parity_rows(lift):
        yield from clauses_for((sites,), charge)


def raw_nullity(lift):
    rows = (sum(1 << (v-1) for v in sites) for sites, _ in raw_parity_rows(lift))
    return 2*lift.fibers - rank(rows)


def excess(lift, word):
    pairs = twin_pairs(word, lift.fibers)
    weight = sum((rhs ^ RAW_TABLES[pairs[a] | (pairs[b] << 2) | (pairs[c] << 4)]).bit_count()
                 for (a, b, c), rhs in lift.base)
    return weight - 4*len(lift.gates)


def native_parity_weights(decorated):
    h0, h1, h2, h3 = thermal_table(decorated)
    return h1**3 * h3, h0 * h2**3


def sharp_verifier(lift, word):
    return 16*excess(lift, word) < 3*len(lift.clauses)
