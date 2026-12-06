"""Price compatible endpoint mass to read exact signed multiplicities from full numbered banks."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import partial
from itertools import combinations

from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word, majority_word
from identifying_left_queries_from_opposite_folded_banks import bank_scopes
from merging_differently_trimmed_queries_on_twin_sat_sites import oriented_alias_classes, twin_numbered_word
from reading_folded_sat_domains_after_support_erasing_trims import retained_primary_word
from reading_union_labels_on_punctured_folded_sat_scopes import balanced_components, punctured_domain_relations


def maximum_endpoint_mass(sites, edges, weights, max_removed):
    """Optimize the weight in all balanced components of one punctured signed graph."""
    if max_removed < 0 or any(w < 0 for w in weights.values()):
        raise ValueError("invalid puncture budget or endpoint mass")
    adjacency = {v: [] for v in sites}
    for a, b, sign in set(edges):
        parity = 1 ^ sign
        adjacency[a].append((b, parity))
        adjacency[b].append((a, parity))
    upper = sum(weights.get(v, 0) for v in sites)
    order = sorted(sites, key=lambda v: (-len(adjacency[v]), v))
    best = 0
    for size in range(1 + min(max_removed, len(order))):
        for removed in combinations(order, size):
            value = sum(weights.get(v, 0) for component in balanced_components(order, adjacency, set(removed))
                        for v in component)
            best = max(best, value)
            if best == upper:
                return best
    return best


def endpoint_weights(law):
    result = Counter()
    for (a, b, _), probability in law.items():
        mass = Fraction(probability)/2
        result[a] += mass
        result[b] += mass
    return result


def occurrence_counts(original, laws, relations, union, *, max_removed, component_mass=None):
    """A fresh signed dictator law prices each of its five old occurrence records."""
    banks, local = bank_scopes(laws)
    if len(local) != len(relations) or len(local) != len(original.local_axes):
        raise ValueError("inconsistent local scope data")
    incident = defaultdict(list)
    for clause in original.clauses:
        for literal in clause:
            incident[abs(literal)].append(clause)
    selected = {}
    counts = Counter()
    for bank, name in sorted(original.bank_literals.items()):
        v = abs(name)
        if v in selected:
            continue
        selected[v] = bank
        key = tuple(map(frozenset, banks[bank]))
        arm = laws[key][0] if key in laws else laws[key[::-1]][1]
        weights = endpoint_weights(arm)
        estimates = Counter()
        for (sites, indices, arms), (order, words), labels, axes in zip(
                local, relations, union, original.local_axes, strict=True):
            if bank not in indices:
                continue
            if indices != order:
                raise ValueError("misaligned bank indices")
            scope_mass = sum(weights.get(x, 0) for x in sites)
            axis = {abs(n):(i, int(n < 0)) for i, n in axes}
            baseline = next(iter(words))
            for clause in incident[v]:
                if not all(abs(lit) in axis for lit in clause):
                    continue
                needed = {axis[abs(lit)][0]:int(lit < 0) ^ axis[abs(lit)][1] for lit in clause}
                positions = [i for i, _ in axes]
                matches = [label for label in labels if all(label[i] == needed.get(i, baseline[i]) for i in positions)]
                if len(matches) > 1:
                    raise ValueError("the site bits do not distinguish the candidate")
                compatible = 0
                if matches:
                    edges = (e for pair, side in zip(arms, matches[0], strict=True) for e in pair[side])
                    if component_mass is None:
                        compatible = maximum_endpoint_mass(sites, edges, weights, max_removed)
                    else:
                        compatible = component_mass(sites, edges, weights)
                estimates[clause] += scope_mass-compatible
        integers = {clause:round(5*estimates[clause]) for clause in incident[v]}
        if min(integers.values()) < 1 or sum(integers.values()) != 5:
            raise ValueError("rounded signed multiplicities do not give old degree five")
        for clause, count in integers.items():
            if counts.setdefault(clause, count) != count:
                raise ValueError("the three endpoints disagree on an old signed count")
    if set(selected) != incident.keys():
        raise ValueError("a recovered site has no dictator bank")
    return counts


def occurrence_weighted_numbered_word(printed, repetitions, old_word=majority_word, *,
                                      measure_counts=None, right_exterior=None, right_from_banks=None,
                                      right_from_union=None):
    """Score the occurrence-weighted old constructor on the same numbered native input."""
    printed = tuple(map(tuple, printed))
    direct = twin_numbered_word(printed, repetitions, old_word)
    if not direct[1]:
        return direct
    d, q = 7**repetitions, 5**repetitions
    def measured(observed):
        return oriented_alias_classes(observed, 5, Fraction(1, 8*q)).fresh_laws
    def price(original, laws, relations, union):
        # The relation reader has already verified that a full d-entry mask domain fits.
        if measure_counts is not None:
            return measure_counts(original, laws, relations, union, repetitions=repetitions)
        return occurrence_counts(original, laws, relations, union, max_removed=q*q*(1 << (d-d//7)))
    read = partial(retained_primary_word, read_supports=measured,
                   read_relations=partial(punctured_domain_relations, repetitions=repetitions),
                   clause_counts=price, right_exterior=right_exterior, right_from_banks=right_from_banks,
                   right_from_union=right_from_union)
    weighted = closest_numbered_word(printed, old_word, read_primary=read)
    return min((direct, weighted), key=lambda pair: pair[1])
