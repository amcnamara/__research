"""Compare the signed common-column, global order and regular criteria on the same raw return."""

from collections import Counter
from itertools import product
import json
from pathlib import Path

from a_received_common_orientation_for_signed_nomination_costs import (
    affine_terms, common_orientation_word, conditional_supports, select_split,
)
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_connected_regular_horn_heads_with_r10_minors import R10, limb_requests
from check_marked_cographic_prices_and_both_horn_head_words import marked_native_scores
from check_named_horn_regions_at_growing_boundary_arity import switched
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from marked_cographic_syndromes_on_antipodal_horn_regions import (
    paid_orientation_word, priced_nomination_word, signed_odd_price,
)
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from one_positive_seed_in_the_signed_sat_ring import acquire_regional_horn_heads, read_ring, read_split, split_work
from optimizing_whole_star_failures_on_linear_interfaces import minimum_bad_blocks, ranks_and_suffix
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def observed_order(work):
    record = {}
    def solve(price):
        def choose(cols, weights):
            split = select_split(cols)
            assert split.hub is not None
            outcomes = conditional_supports(split, weights, split.width_bound)
            winner = min((s for s in outcomes if s is not None), key=lambda s: s[0])
            order = [split.other[i] for members,_ in split.parts for i in members]+[split.hub]
            forms = affine_terms(cols[:-1], cols[-1])
            old = max(ranks_and_suffix(forms)[0])
            replay = minimum_bad_blocks([forms[i] for i in order], width_cap=split.width_bound+1,
                                        weights=[weights[i] for i in order])
            assert replay.bad == winner[0]
            record.update(hub=split.hub, conditional=[None if q is None else q[0] for q in outcomes],
                          parts=[len(g) for g,_ in split.parts], old=old, grouped=max(replay.widths))
            return winner[1]
        return paid_orientation_word(price, choose)
    word, d, _ = priced_nomination_word(signed_tables(work), work, solve)
    assert loss(work, word) == d
    return d, record


def blind_case(quartet=False):
    rows, _, _ = limb_requests([3,3], quartet=quartet)
    tables, _ = mandatory_requests(rows)
    received, _ = switched(tables, 901812)
    work = table_rows(received)
    raw, _ = disguise(encode(split_work(work)).rows, 357188+quartet)
    # Both full entries now receive exactly the same bag of signed, renumbered clauses.
    counts = Counter(raw)
    assert acquire_regional_horn_heads(counts, regular=True) is None
    raw_read, _, _ = read_split(read_ring(counts).old)
    d, data = observed_order(raw_read)
    assert d == int(quartet) and data["parts"] == [9,9]
    saved = marked_native_scores(work, d, 357188+quartet, 88401, common=True)
    return data, saved


def all_two_limb_targets():
    for t in product(range(32), repeat=2):
        rows, _, _ = limb_requests(t)
        price = signed_odd_price(rows, [1]*len(rows))
        word, lost, _ = common_orientation_word(price)
        assert lost == 0 and all(sum(word[abs(v)] ^ (v < 0) for v in row) == 1 for row in rows)
    return 32**2


def interleaved_order(limbs):
    rows, free, blocks = limb_requests([3]*limbs)
    price = signed_odd_price(rows, [1]*len(rows))
    # The supplied order takes all four nonportal triple columns per limb
    # before their five units; the blind procedure receives these positions only.
    order = [v for names,_ in blocks for v in names[6:]]+[v for names,_ in blocks for v in names[:5]]+[1]
    standard, _ = standard_columns([price.columns[i] for i in free+order]+[price.syndrome])
    shift = max(standard[:len(free)]).bit_length()
    cols = [c >> shift for c in standard[len(free):]]
    forms = affine_terms(cols[:-1],cols[-1])
    width = max(ranks_and_suffix(forms)[0])
    assert width >= 4*limbs
    split = select_split(cols)
    assert split.hub == len(order)-1 and split.width_bound == 4
    wins = conditional_supports(split, [price.weights[v] for v in order], 4)
    assert min(q[0] for q in wins) == 6*limbs
    return limbs, width, split.width_bound, [q[0] for q in wins]


if __name__ == "__main__":
    archive = json.loads(Path(__file__).with_name("common_orientation_horn_native_words.json").read_text())
    for key,q in (("hostile",False),("quartet",True)):
        data, got = blind_case(q)
        assert got == archive[key]
        print("Blind paid separator and complete signed verifier words", key, data,
              [(x["clauses"],x["unsatisfied"]) for x in got.values()])
    for j in (2,5,13):
        print("Interleaved whole input versus an acquired limb order", interleaved_order(j))
    print("All signed two-limb targets returned perfect", all_two_limb_targets())
