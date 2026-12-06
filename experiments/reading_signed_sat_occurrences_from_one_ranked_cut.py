"""Recover the five signed occurrence counts by pricing one fixed set of balanced endpoints."""

from fractions import Fraction
from functools import partial

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from merging_differently_trimmed_queries_on_twin_sat_sites import oriented_alias_classes
from reading_folded_sat_domains_after_support_erasing_trims import retained_primary_word
from reading_folded_sat_unions_by_ranked_bank_degrees import (
    numbered_ranked_trial, ranked_relation_data, surviving_adjacency,
)
from reading_signed_counts_from_punctured_sat_banks import occurrence_counts
from reading_union_labels_on_punctured_folded_sat_scopes import balanced_components


def balanced_endpoint_mass(sites, edges, weights, removed):
    """Evaluate the fresh endpoint law on the balanced components after the saved cut."""
    if not set(removed) <= set(sites):
        raise ValueError("the saved cut contains a different right question")
    keep = set(sites) - set(removed)
    adjacency = surviving_adjacency(keep,edges)
    return sum(weights.get(v,0) for piece in balanced_components(keep,adjacency,set()) for v in piece)


def fixed_cut_occurrences(original, laws, relations, union, cuts):
    def measure(sites, edges, weights):
        return balanced_endpoint_mass(sites,edges,weights,cuts[frozenset(sites)])
    return occurrence_counts(original,laws,relations,union,max_removed=0,component_mass=measure)


def ranked_count_primary(rows, old_word, *, repetitions):
    # Scope the saved data to one numbered divisor and primary layout.
    cuts = {}
    def observe(observed):
        return oriented_alias_classes(observed,5,Fraction(1,8*5**repetitions)).fresh_laws
    def read(supports):
        relations, union, saved = ranked_relation_data(supports,repetitions)
        cuts.update(saved)
        return relations, union
    def price(original,laws,relations,union):
        return fixed_cut_occurrences(original,laws,relations,union,cuts)
    return retained_primary_word(rows,old_word,read_supports=observe,read_relations=read,clause_counts=price)


def ranked_occurrence_numbered_word(printed, repetitions, old_word=majority_word):
    """Return the scored occurrence-weighted word without either subset-deletion search."""
    read = partial(ranked_count_primary,repetitions=repetitions)
    return numbered_ranked_trial(printed,repetitions,old_word,read)
