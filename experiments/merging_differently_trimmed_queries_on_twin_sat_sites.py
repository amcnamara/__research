"""Identify oriented query classes from two tiers of observed hypergeometric conditionals."""

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cache, partial
from math import comb

from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word, majority_word
from reading_folded_sat_domains_after_support_erasing_trims import retained_primary_word
from reading_union_labels_on_punctured_folded_sat_scopes import overlap_numbered_word, punctured_domain_relations


def choose_multisets(items, needed):
    """Enumerate distinct draws, their selection multiplicity and the remaining counts."""
    def visit(i, left, drawn, remaining, ways):
        if i == len(items):
            if not left:
                yield tuple(drawn), ways, tuple(remaining)
            return
        token, count = items[i]
        for take in range(min(left, count) + 1):
            extra = [(token, count-take)] if take < count else []
            yield from visit(i+1, left-take, drawn+[token]*take, remaining+extra, ways*comb(count, take))
    return tuple(visit(0, needed, [], [], 1))


@dataclass
class OrientedClasses:
    supports: set
    parent_events: int
    child_events: int
    distinct_means: int
    pure_events: int
    fresh_laws: dict = field(default_factory=dict)


def oriented_alias_classes(observed, anchor_size, threshold):
    """Compare both ordered banks before pooling the supports from equivalent parent anchors."""
    if anchor_size <= 0 or not 0 < threshold < 1:
        raise ValueError("positive anchors and a separation threshold in (0,1) are required")
    k = 2*anchor_size
    choices = cache(choose_multisets)
    moments = {}
    size = sum(observed.stars[0][0].values())
    if size <= k:
        raise ValueError("a fresh record must remain in each bank")
    for a, b, weight in observed.stars:
        if sum(a.values()) != size or sum(b.values()) != size:
            raise ValueError("all banks must have the same arity")
        left = choices(tuple(sorted(a.items())), k)
        right = choices(tuple(sorted(b.items())), k)
        for e, ways_a, remaining_a in left:
            for f, ways_b, remaining_b in right:
                m = weight*ways_a*ways_b
                entry = moments.setdefault((e, f), [0, Counter(), Counter()])
                entry[0] += m
                for token, count in remaining_a:
                    entry[1][token] += m*count
                for token, count in remaining_b:
                    entry[2][token] += m*count

    mean_ids = {}
    means = []
    extensions = defaultdict(set)
    for (e, f), (mass, left, right) in moments.items():
        denominator = mass*(size-k)
        key = tuple(tuple(sorted((t, Fraction(n, denominator)) for t, n in arm.items()))
                    for arm in (left, right))
        j = mean_ids.setdefault(key, len(means))
        if j == len(means):
            means.append(tuple(dict(arm) for arm in key))
        parents_e = choices(tuple(sorted(Counter(e).items())), anchor_size)
        parents_f = choices(tuple(sorted(Counter(f).items())), anchor_size)
        for p, _, _ in parents_e:
            for q, _, _ in parents_f:
                extensions[p, q].add(j)

    clusters,pure = group_child_means(means,extensions,threshold)
    fresh_laws = {}
    for root,ids in clusters.items():
        support = tuple(frozenset(token for j in ids for token in means[j][side]) for side in (0,1))
        fresh_laws[support] = means[root]
    return OrientedClasses(set(fresh_laws), len(extensions), len(moments), len(means), pure, fresh_laws)


def group_child_means(means, extensions, threshold):
    """Group the measured child laws of parents passing the two-arm separation test."""
    @cache
    def near(i, j):
        for left, right in zip(means[i], means[j], strict=True):
            if sum(abs(left.get(t, 0)-right.get(t, 0)) for t in left.keys() | right.keys()) > 2*threshold:
                return False
        return True

    groups = {}
    pure = 0
    for ids in extensions.values():
        first = min(ids)
        if not all(near(first, other) for other in ids):
            continue
        pure += 1
        group = next((root for root in groups if near(root, first)), first)
        groups.setdefault(group,set()).update(ids)
    return groups,pure


def twin_numbered_word(printed, repetitions, old_word=majority_word):
    """Include the structural query inverse after the simpler scored entries on the same input."""
    printed = tuple(tuple(row) for row in printed)
    direct = overlap_numbered_word(printed, repetitions, old_word)
    if direct[1] == 0:
        return direct

    def grouped(observed):
        return oriented_alias_classes(observed, 5, Fraction(1, 8*5**repetitions)).supports

    relations = partial(punctured_domain_relations, repetitions=repetitions)
    primary = partial(retained_primary_word, read_relations=relations, read_supports=grouped)
    alternative = closest_numbered_word(printed, old_word, read_primary=primary)
    return min((direct, alternative), key=lambda pair: pair[1])
