"""One common character with a bounded number of exceptional coordinates in its expansion."""

from functools import partial
from itertools import combinations, product

from discounting_incompatible_signed_sat_scopes import discounted_word
from odd_right_characters_from_recovered_signed_sat_domains import recovered_odd_exterior
from odd_right_labels_for_conditioned_folded_sat_queries import local_word
from reading_signed_counts_from_punctured_sat_banks import occurrence_weighted_numbered_word


def truncated_labels(model, scopes):
    """Use the received old axes. Other kinds of incompatible scopes use the usual exact section."""
    local = []
    bad = 0
    for scope in scopes:
        target = local_word(scope, model.word)
        allowed = model.allowed[scope]
        if target in allowed:
            local.append((target,))
            continue
        if len(allowed) < 6:
            return model.right_labels(scopes)
        first = next(e for e in (1, 2, 4) if target ^ e in allowed)
        other = next(f for f in (1, 2, 4) if f != first and
                     target ^ f in allowed and target ^ first ^ f in allowed)
        local.append((target ^ first, target ^ other, target ^ first ^ other))
        bad += 1
    max_replacements = (167*bad+499)//500
    baseline = sum(group[0] << (3*j) for j, group in enumerate(local))
    changes = [tuple((group[0] ^ x) << (3*j) for x in group[1:])
               for j, group in enumerate(local) if len(group) > 1]
    labels = [baseline]
    for size in range(1, max_replacements+1):
        for factors in combinations(changes, size):
            # The changed coordinates occupy disjoint three-bit fields.
            labels.extend(baseline ^ sum(offsets) for offsets in product(*factors))
    return tuple(labels)


def discounted_center(rows):
    word, _ = discounted_word(rows)
    return word


def numbered_truncated_common_word(printed, repetitions, old_word=discounted_center):
    """Score the accepted complete inverse, including already available cheaper native candidates."""
    if type(repetitions) is not int or repetitions < 4:
        raise ValueError("the complete numbered inverse uses at least four repetitions")
    printed = tuple(map(tuple, printed))
    exact = partial(recovered_odd_exterior, repetitions=repetitions)
    best = occurrence_weighted_numbered_word(printed, repetitions, old_word, right_exterior=exact)
    if best[1] == 0:
        return best
    section = partial(recovered_odd_exterior, repetitions=repetitions, choose_support=truncated_labels)
    trial = occurrence_weighted_numbered_word(printed, repetitions, old_word, right_exterior=section)
    return min((best, trial), key=lambda item: item[1])
