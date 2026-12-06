"""Find a verified binary subformula using the old clause types recovered from a prism."""

from collections import defaultdict

from complete_folded_prices_from_three_bipartite_horn_matchings import complete_matching_word
from recovering_the_old_formula_from_signed_prism_conflicts import independent_majority_word, prism_center_word
from two_literal_priorities_on_ordinary_covers import selected_pair, verified_word
from two_point_clause_roles_on_the_received_signed_sat_prism import signed_clause_types


def binary_word_by_type(rows, *, types=None, record=None):
    """Drop the same slot at each occurrence of a type, with an explicit polynomial budget."""
    rows = tuple(rows)
    labels = signed_clause_types(rows) if types is None else tuple(types)
    groups = defaultdict(list)
    for index, label in enumerate(labels):
        groups[label].append(index)
    if not rows or len(labels) != len(rows):
        raise ValueError("expected one received type per nonempty source row")
    if len(groups) > max(8, len(rows).bit_length()):
        raise ValueError("the type count exceeds the polynomial search budget")
    order = sorted(groups)
    dropped = {}
    calls = 0

    def search(depth, partial, pairs):
        nonlocal calls
        label = order[depth]
        extra = tuple(rows[i] for i in groups[label])
        active = partial + extra
        for slot in range(3):
            dropped[label] = slot
            selected = pairs + tuple(selected_pair(row, abs(row[slot])) for row in extra)
            word = verified_word(active, selected)
            calls += 1
            if word is None:
                continue
            if depth + 1 == len(order):
                return word
            answer = search(depth + 1, active, selected)
            if answer is not None:
                return answer
        del dropped[label]
        return None

    word = search(0, (), ())
    if record is not None:
        record.update(types=len(order), binary_calls=calls, dropped=dict(dropped))
    return word


def typed_binary_prism_center(price, record=None):
    def select(rows):
        word = binary_word_by_type(rows, record=record)
        return independent_majority_word(rows) if word is None else word
    return prism_center_word(price, record, choose=select)


def numbered_typed_binary_prism_word(printed):
    return complete_matching_word(printed, typed_binary_prism_center)
