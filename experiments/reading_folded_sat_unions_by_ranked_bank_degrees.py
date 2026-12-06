"""Recover the union of signed SAT evaluations with one anonymous cut per right scope."""

from collections import defaultdict
from dataclasses import dataclass
from functools import partial

from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word, majority_word
from identifying_left_queries_from_opposite_folded_banks import bank_scopes, selector_relations
from reading_exclusive_domains_on_the_complete_folded_sat_display import fits_one_domain
from reading_folded_sat_domains_after_support_erasing_trims import retained_primary_word
from reading_union_labels_on_punctured_folded_sat_scopes import (
    binary_or_retained_numbered_word, enough_balanced_vertices,
)


@dataclass
class RankedCut:
    removed: frozenset
    choices: tuple


def ranked_bank_cut(sites, local, per_bank):
    """Take the largest maximum proper degree in each bank, with numeric ties."""
    sites = frozenset(sites)
    if type(per_bank) is not int or not 0 <= per_bank <= len(sites):
        raise ValueError("the per-bank deletion allowance exceeds its scope")
    choices = []
    removed = set()
    for arms in local:
        if len(arms) != 2:
            raise ValueError("expected the two measured arms of one query")
        degrees = dict.fromkeys(sites, 0)
        for arm in arms:
            neighbors = defaultdict(set)
            for a,b,_ in arm:
                if a not in sites or b not in sites:
                    raise ValueError("a bank endpoint lies outside its right scope")
                if a != b:
                    neighbors[a].add(b)
                    neighbors[b].add(a)
            for v,others in neighbors.items():
                degrees[v] = max(degrees[v],len(others))
        chosen = tuple(sorted(sites,key=lambda v:(-degrees[v],v))[:per_bank])
        removed.update(chosen)
        choices.append(chosen)
    return RankedCut(frozenset(removed),tuple(choices))


def surviving_adjacency(keep, edges):
    """Signed adjacency on exactly the surviving vertices, including surviving isolates."""
    adjacency = {v:[] for v in keep}
    for a,b,h in edges:
        if a in keep and b in keep:
            adjacency[a].append((b,1 ^ h))
            adjacency[b].append((a,1 ^ h))
    return adjacency


def fixed_cut_patterns(sites, local, removed, required, label_limit):
    """Extend only signed prefixes with enough balanced surviving vertices."""
    sites = set(sites)
    if not set(removed) <= sites or not 1 <= required <= len(sites) or label_limit < 1:
        raise ValueError("invalid fixed-deletion parity problem")
    keep = sites - set(removed)
    prefixes = {()}
    scans = 0
    for j in range(len(local)):
        extended = set()
        for prefix in prefixes:
            for side in (0,1):
                pattern = prefix+(side,)
                edges = (e for arms,bit in zip(local[:j+1],pattern,strict=True) for e in arms[bit])
                adjacency = surviving_adjacency(keep,edges)
                scans += 1
                if enough_balanced_vertices(keep, adjacency, set(), required):
                    extended.add(pattern)
                    if len(extended) > label_limit:
                        raise ValueError("too many signed prefixes on the proposed complete scope")
        prefixes = extended
    return prefixes, scans


def complete_rank_parameters(site_count, repetitions=None):
    """Infer the unique complete repetition from the unindexed right roster."""
    if type(site_count) is not int or site_count < 1:
        raise ValueError("expected a nonempty unindexed scope")
    d = 1
    u = 0
    while 7*d <= site_count.bit_length():
        d *= 7
        u += 1
    if u < 4 or repetitions is not None and (type(repetitions) is not int or repetitions != u):
        raise ValueError("the roster does not fit the registered complete repetition")
    size = 1 << (d-1)
    q = 5**u
    if site_count > q*size:
        raise ValueError("the unindexed roster falls between the possible complete sizes")
    return u, d, q, size, q*q*(1 << (d-d//7))


def ranked_relation_data(supports, repetitions=None):
    """Save the exact cut used to compute each union for a subsequent endpoint measurement."""
    _, local_scopes = bank_scopes(supports)
    if not local_scopes:
        raise ValueError("no unindexed signed scope")
    parameters = [complete_rank_parameters(len(sites),repetitions) for sites,_,_ in local_scopes]
    if len({u for u,_,_,_,_ in parameters}) != 1:
        raise ValueError("different right scopes suggest different complete repetitions")
    _, relations = selector_relations(supports)
    unions = []
    cuts = {}
    for (sites,indices,local),(prefix_indices,words),(u,d,q,size,per_bank) in zip(
            local_scopes,relations,parameters,strict=True):
        if indices != prefix_indices or not words:
            raise ValueError("inconsistent common-word roster")
        if len(local) > 3**u*(1 << (1 << u)):
            raise ValueError("too many distinct incident queries for the proposed chart")
        if len(sites) == size:
            unions.append(set(words))
            cuts[frozenset(sites)] = frozenset()
            continue
        cut = ranked_bank_cut(sites,local,per_bank)
        cuts[frozenset(sites)] = cut.removed
        labels,_ = fixed_cut_patterns(sites,local,cut.removed,size//2,q*d)
        if not words.keys() <= labels:
            raise ValueError("a common word is missing from the ranked union")
        unions.append(labels)
    return relations, unions, cuts


def ranked_domain_relations(supports, repetitions=None):
    """Compute uncut common words and pre-axis union patterns from the same signed banks."""
    relations, unions, _ = ranked_relation_data(supports,repetitions)
    return relations, unions


def numbered_ranked_trial(printed, repetitions, old_word, read_primary):
    """Retain the incumbent native word across every admitted divisor of the new trial."""
    if type(repetitions) is not int or repetitions < 4:
        raise ValueError("the complete ranked union requires at least four repetitions")
    printed = tuple(map(tuple,printed))
    best = binary_or_retained_numbered_word(printed,old_word)
    if best[1] == 0 or not fits_one_domain(3*len(printed),repetitions):
        return best
    trial = closest_numbered_word(printed,old_word,read_primary=read_primary)
    return min((best,trial),key=lambda pair:pair[1])


def ranked_union_numbered_word(printed, repetitions, old_word=majority_word):
    """Try constant pivots, common-label words and the ranked union on the numbered file."""
    read = partial(retained_primary_word,read_relations=partial(ranked_domain_relations,
                                                               repetitions=repetitions),anchor_size=5)
    return numbered_ranked_trial(printed,repetitions,old_word,read)
