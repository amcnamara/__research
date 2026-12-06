"""Assemble a named SAT word from the measured unions and the exact bank-degree sections."""

from functools import partial

from exact_folded_sat_domains_by_signed_bank_degrees import read_exact_scope
from optimized_pivot_prices_for_odd_sat_characters import minority_word
from reading_a_numbered_and_degree_from_folded_sat_clauses import numbered_and_degree_word
from reading_exclusive_domains_on_the_complete_folded_sat_display import (
    fits_one_domain, numbered_exclusive_word, signed_scope_inputs,
)
from reading_signed_counts_from_punctured_sat_banks import occurrence_weighted_numbered_word


def complete_degree_exterior(original, relations, center, supports, union, *, repetitions):
    """Use the already recovered union of signed label vectors on each measured scope."""
    result = {}
    inputs = signed_scope_inputs(original, relations, supports, repetitions)
    for (sites, local, columns, scopes, clauses), labels in zip(inputs, union, strict=True):
        if not fits_one_domain(len(sites), repetitions):
            raise ValueError("the complete domain does not fit the received bank roster")
        chart = read_exact_scope(sites, local, columns, scopes, clauses, center, labels)
        if result.keys() & sites:
            raise ValueError("distinct right questions share a displayed mask")
        result.update(dict.fromkeys(sites, 0))
        for section in chart.sections.values():
            result.update(section.bits)
    if not result:
        raise ValueError("no signed right question for the exact-domain word")
    return result


def numbered_degree_word(printed, repetitions, old_word=minority_word, *, alphabet=512):
    """Score the complete-law reader and both measured finite chart words on the given clauses."""
    if type(repetitions) is not int or repetitions < 4:
        raise ValueError("the numbered complete-law inverse requires at least four repetitions")
    printed = tuple(map(tuple, printed))
    if fits_one_domain(3*len(printed), repetitions):
        best = occurrence_weighted_numbered_word(printed, repetitions, old_word, right_from_union=partial(
            complete_degree_exterior, repetitions=repetitions))
    else:
        best = numbered_exclusive_word(printed, repetitions, old_word)
    if best[1] == 0:
        return best
    try:
        read = numbered_and_degree_word(printed, alphabet=alphabet)
    except ValueError:
        return best
    return min((best, *read.words['minority'], *read.words['majority']), key=lambda outcome: outcome[1])
