"""Construct the shared odd right word from measured old axes and actual local solutions."""

from fractions import Fraction
from functools import partial
from math import prod

from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word
from merging_differently_trimmed_queries_on_twin_sat_sites import oriented_alias_classes, twin_numbered_word
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters
from reading_folded_sat_domains_after_support_erasing_trims import retained_primary_word
from reading_signed_counts_from_punctured_sat_banks import occurrence_weighted_numbered_word
from reading_signed_sat_multiplicities_with_two_calibrated_banks import (
    exterior_at_received_bits, numbered_occurrence_comparisons,
)
from reading_union_labels_on_punctured_folded_sat_scopes import punctured_domain_relations
from recovering_original_clauses_from_repeated_query_evaluations import OriginalClauses
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import repeated_pair_old_word


def odd_word_at_points(words, points):
    """Use the same named bit chart at every selected label, with its received gauge."""
    if not points or len(points) % 2 != 1 or len(set(points)) != len(points):
        raise ValueError("a right character needs an odd set of distinct local labels")
    result = dict(words[points[0]])
    for point in points[1:]:
        values = words[point]
        if result.keys() != values.keys():
            raise ValueError("the local evaluations have different right-site rosters")
        for site, value in values.items():
            result[site] ^= value
    return result


def calibrated_right_tables(packet):
    """Recover every common allowed point and its named evaluations on a moving triple."""
    clauses = tuple(packet.counts.elements())
    model = SharedRightCharacters(clauses)
    scopes = {row: tuple(sorted(map(abs, row))) for row in packet.counts}
    allowed = {scope: sorted(points) for scope, points in model.allowed.items()}
    names = {scope: set() for scope in allowed}
    axes = {scope: {v: i for i, v in enumerate(scope)} for scope in allowed}
    for row, edges in packet.triangles:
        for edge, _ in edges:
            names[scopes[row]].update(edge)
    for edge, row, _, _, _ in packet.probes:
        names[scopes[row]].update(edge)

    tables = {scope: {} for scope in allowed}
    padding = {}
    for j in range(max(map(len, allowed.values()))):
        chosen = {scope: points[j % len(points)] for scope, points in allowed.items()}
        def bit(row, v):
            scope = scopes[row]
            return (chosen[scope] >> axes[scope][v]) & 1
        word = exterior_at_received_bits(packet, bit)
        for scope, points in allowed.items():
            if j < len(points):
                label = tuple((chosen[scope] >> i) & 1 for i in range(3))
                tables[scope][label] = {v: word[v] for v in names[scope]}
        if j == 0:
            padding = {v: word[v] for edge, _ in packet.padding for v in edge}

    original = OriginalClauses(clauses, {}, [tuple(enumerate(scope)) for scope in allowed])
    relations = [(scope, tables[scope]) for scope in allowed]
    return original, relations, padding


def calibrated_odd_exterior(packet, center):
    """Use the production signed-axis lookup on the measured moving triples."""
    original, relations, padding = calibrated_right_tables(packet)
    bits = recovered_odd_exterior(original, relations, center, repetitions=1)
    if padding.keys() & bits.keys():
        raise ValueError("a calibration pad shares an evaluation address")
    return padding | bits


def numbered_calibrated_character_pairs(printed, *, old_word=None):
    """Compare two right sections at the measured majority and any applicable old-word rule."""
    centers = {}
    sections = {"odd": ("weighted", calibrated_odd_exterior)}
    if old_word is not None:
        def choose(counts):
            try:
                return old_word(counts.elements())
            except ValueError:
                return None
        centers["chosen"] = choose
        sections["chosen-odd"] = "chosen", calibrated_odd_exterior
    return numbered_occurrence_comparisons(printed, additional_centers=centers,
                                           additional_sections=sections)


def recovered_odd_exterior(original, relations, old, *, repetitions, choose_support=None):
    """Look up every member of the shared character in the acquired old-bit frame."""
    model = SharedRightCharacters(original.clauses, old)
    exterior = {}
    for axes, (indices, labels) in zip(original.local_axes, relations, strict=True):
        columns = {abs(literal): (k, literal < 0) for k, literal in axes}
        if len(columns) != len(axes) or len(columns) != 3*repetitions:
            raise ValueError("the local axes have the wrong disjoint repetition size")
        if any(k < 0 or k >= len(indices) for k, _ in columns.values()):
            raise ValueError("a local axis lies outside the saved arm vector")
        scopes = sorted(scope for scope in model.allowed if all(v in columns for v in scope))
        sites = [v for scope in scopes for v in scope]
        if len(sites) != len(columns) or set(sites) != columns.keys():
            raise ValueError("the local signed clauses do not partition the old axes")
        # This check precedes the product construction even on a wrong block length.
        if prod(len(model.allowed[scope]) for scope in scopes) != len(labels):
            raise ValueError("the received table lacks the full common evaluation product")
        words = {}
        for label, mask_word in labels.items():
            if len(label) != len(indices):
                raise ValueError("the saved word has a malformed arm vector")
            point = sum((label[k] ^ gauge) << j
                        for j, v in enumerate(sites) for k, gauge in [columns[v]])
            if point in words or any(((point >> (3*j)) & 7) not in model.allowed[scope]
                                     for j, scope in enumerate(scopes)):
                raise ValueError("the old axes repeat or misidentify a common label")
            words[point] = mask_word
        selected = model.right_labels(scopes) if choose_support is None else choose_support(model, scopes)
        bits = odd_word_at_points(words, selected)
        if exterior.keys() & bits.keys():
            raise ValueError("different right questions share a recorded site")
        exterior.update(bits)
    if not exterior:
        raise ValueError("the acquired local evaluations give no right word")
    return exterior


def numbered_domain_character_word(printed, repetitions, old_word=repeated_pair_old_word):
    """Score the earlier complete-law sections and the recovered common-table product."""
    if type(repetitions) is not int or repetitions < 4:
        raise ValueError("the complete domain inverse requires at least four repetitions")
    printed = tuple(map(tuple, printed))
    direct = twin_numbered_word(printed, repetitions, old_word)
    if direct[1] == 0:
        return direct

    def grouped(observed):
        return oriented_alias_classes(observed, 5, Fraction(1, 8*5**repetitions)).supports

    read = partial(retained_primary_word, read_supports=grouped,
                   read_relations=partial(punctured_domain_relations, repetitions=repetitions),
                   right_exterior=partial(recovered_odd_exterior, repetitions=repetitions))
    product_word = closest_numbered_word(printed, old_word, read_primary=read)
    return min((direct, product_word), key=lambda answer: answer[1])


def numbered_odd_character_word(printed, repetitions, old_word=repeated_pair_old_word, *, occurrence_weighted=False):
    """Return the best literally scored word from the complete and calibrated sections."""
    printed = tuple(map(tuple, printed))
    if occurrence_weighted:
        if type(repetitions) is not int or repetitions < 4:
            raise ValueError("the complete domain inverse requires at least four repetitions")
        best = occurrence_weighted_numbered_word(
            printed, repetitions, old_word, right_exterior=partial(recovered_odd_exterior, repetitions=repetitions))
    else:
        best = numbered_domain_character_word(printed, repetitions, old_word)
    if best[1] == 0:
        return best
    for chart in numbered_calibrated_character_pairs(printed, old_word=old_word):
        for rule in ("chosen-odd", "chosen", "odd", "weighted", "distinct", "matched"):
            for candidate in chart.readouts.get(rule, ()):
                if candidate[1] < best[1]:
                    best = candidate
                    if best[1] == 0:
                        return best
    return best
