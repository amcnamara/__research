"""Read union evaluations across overlapping hidden mask domains from their signed edges."""

from functools import partial
from itertools import chain, combinations

from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word, majority_word
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from identifying_left_queries_from_opposite_folded_banks import bank_scopes, selector_relations
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from reading_folded_sat_domains_after_support_erasing_trims import retained_numbered_word, retained_primary_word
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word


def balanced_components(sites, adjacency, removed):
    """Yield the connected components admitting a parity potential, with omissions fixed."""
    values = {}
    for start in sites:
        if start in removed or start in values:
            continue
        values[start] = 0
        pending = [start]
        balanced = True
        component = []
        while pending:
            vertex = pending.pop()
            component.append(vertex)
            for other, parity in adjacency[vertex]:
                if other in removed:
                    continue
                expected = values[vertex] ^ parity
                if other in values:
                    if values[other] != expected:
                        balanced = False
                else:
                    values[other] = expected
                    pending.append(other)
        if balanced:
            yield component


def enough_balanced_vertices(sites, adjacency, removed, required):
    """A balanced signed component admits both orientations and an unbalanced one admits neither."""
    count = 0
    for component in balanced_components(sites, adjacency, removed):
        count += len(component)
        if count >= required:
            return True
    return False


def large_partial_solution(sites, edges, max_removed, required):
    """Test exactly whether a bounded vertex deletion permits the required nonzero support."""
    if not 1 <= required <= len(sites) or max_removed < 0:
        raise ValueError("invalid size for a punctured parity test")
    adjacency = {v: [] for v in sites}
    for a, b, h in set(edges):
        adjacency[a].append((b, 1 ^ h))
        adjacency[b].append((a, 1 ^ h))
    order = sorted(sites, key=lambda v: (-len(adjacency[v]), v))
    for size in range(1 + min(max_removed, len(order) - required)):
        for deleted in combinations(order, size):
            if enough_balanced_vertices(order, adjacency, set(deleted), required):
                return True
    return False


def union_patterns(sites, local, max_removed, required, label_limit):
    prefixes = {()}
    for k in range(len(local)):
        extensions = set()
        for prefix in prefixes:
            for side in (0, 1):
                candidate = prefix + (side,)
                edges = chain.from_iterable(arms[b] for arms, b in zip(local, candidate))
                if large_partial_solution(sites, edges, max_removed, required):
                    extensions.add(candidate)
                    if len(extensions) > label_limit:
                        raise ValueError("too many partial evaluations on the received scope")
        prefixes = extensions
    return prefixes


def punctured_domain_relations(supports, repetitions):
    """Use the full fixed-repetition inventory to read Y by exact parity and Z by punctured parity."""
    if repetitions < 4:
        raise ValueError("the domain overlap estimate needs at least four copies")
    _, local_scopes = bank_scopes(supports)
    if not local_scopes:
        raise ValueError("no right mask domain remains")
    _, relations = selector_relations(supports)
    d = 7**repetitions
    q = 5**repetitions
    union = []
    for (sites, indices, local), (prefix_indices, words) in zip(local_scopes, relations, strict=True):
        if d > len(sites).bit_length() or indices != prefix_indices or not words:
            raise ValueError("incomplete right mask domain")
        size = 1 << (d-1)
        if len(sites) > q * size:
            raise ValueError("too many right masks at this repetition")
        if len(sites) == size:
            union.append(set(words))
            continue
        max_removed = q * (1 << (d - d//7))
        labels = union_patterns(sites, local, max_removed, size//2, q*d)
        if not words.keys() <= labels:
            raise ValueError("a common evaluation is missing from the union")
        union.append(labels)
    return relations, union


def first_constant_pivot(source):
    """Return the first constant pivot and its satisfying exterior on decoded numbered rows."""
    exterior = {abs(v) for _, a, b in source.rows for v in (a, b)}
    for value in (0, 1):
        active = [(a, b) for p, a, b in source.rows if (p < 0) == value]
        bits = named_two_sat(exterior, active)
        if bits is not None:
            return value,bits
    return None


def binary_or_retained_numbered_word(printed, old_word=majority_word, *, fallback=None):
    """Try both constant pivots before the specified fallback or the retained common-label section."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated = record_from_native(printed)
    handled = first_constant_pivot(source)
    if handled is not None:
        value,bits = handled
        bits.update((s.pivot, value) for s in source.stars)
        identity = {abs(v): abs(v) for row in printed for v in row}
        return lift_literal_word(printed, source.rows, decorated, identity, bits, 0)
    return (retained_numbered_word if fallback is None else fallback)(printed, old_word)


def overlap_numbered_word(printed, repetitions, old_word=majority_word):
    """Try the fixed-pivot binary section, the common labels, and the full union on the named input."""
    printed = tuple(map(tuple, printed))
    direct = binary_or_retained_numbered_word(printed, old_word)
    if direct[1] == 0:
        return direct
    relations = partial(punctured_domain_relations, repetitions=repetitions)
    read_primary = partial(retained_primary_word, read_relations=relations, anchor_size=5)
    alternative = closest_numbered_word(printed, old_word, read_primary=read_primary)
    return min((direct, alternative), key=lambda pair: pair[1])
