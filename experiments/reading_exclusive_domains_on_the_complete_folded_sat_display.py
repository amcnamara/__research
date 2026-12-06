"""Read a labeled section on almost all individual mask names after arbitrary legal trims."""

from collections import defaultdict
from dataclasses import dataclass
from functools import partial
from itertools import chain
from math import prod

import networkx as nx

from exclusive_folded_sat_names_from_signed_components import (
    numbered_two_domain_word, partial_word, separate_components,
)
from identifying_left_queries_from_opposite_folded_banks import bank_scopes
from odd_right_characters_from_recovered_signed_sat_domains import odd_word_at_points
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters
from optimized_pivot_prices_for_odd_sat_characters import minority_word
from reading_signed_counts_from_punctured_sat_banks import occurrence_weighted_numbered_word
from reading_union_labels_on_punctured_folded_sat_scopes import binary_or_retained_numbered_word


@dataclass
class DomainSection:
    # holes uses one missing three-bit label per ordered old triple.
    holes: tuple
    component: tuple
    labels: dict
    support: tuple
    bits: dict


def fits_one_domain(site_bound, u):
    bits = site_bound.bit_length()
    return site_bound > 0 and u <= bits.bit_length() and 7**u <= bits


def scope_parameters(site_count, u):
    """Reject insufficient explicit rosters before forming a double-exponential size."""
    if type(u) is not int or u < 4 or site_count < 1:
        raise ValueError("expected a nonempty full repeated scope at u >= 4")
    if not fits_one_domain(site_count, u):
        raise ValueError("a full folded domain does not fit the displayed scope")
    d, q = 7**u, 5**u
    size = 1 << (d-1)
    if site_count > q*size:
        raise ValueError("the scope has more names than all constituent domains")
    budget = q*q*(1 << (d-d//7))
    required = size - (2*size)//35**u
    return d, q, size, budget, required


def identify_section(component, local, columns, scopes, clauses, center, required):
    """Test all old points against the signed dictator edges on this unlabeled component."""
    ordered_sites = tuple(chain.from_iterable(scopes))
    if len(columns) != len(ordered_sites) or set(ordered_sites) != columns.keys():
        raise ValueError("the recovered old triples do not partition the local axes")
    labels = {}
    for y in range(1 << len(ordered_sites)):
        selected = (local[k][((y >> j) & 1) ^ gauge] for j, v in enumerate(ordered_sites)
                    for k, gauge in [columns[v]])
        word = partial_word(component, chain.from_iterable(selected), required)
        if word is not None:
            labels[y] = {v: word.get(v, 0) for v in component}
    possible = [set((y >> (3*j)) & 7 for y in labels) for j in range(len(scopes))]
    if any(len(s) != 7 for s in possible) or len(labels) != prod(map(len, possible)):
        raise ValueError("the accepted points do not form a seven-corner product")
    holes = tuple((set(range(8)) - s).pop() for s in possible)
    rows = [tuple(-v if h >> j & 1 else v for j, v in enumerate(scope))
            for scope, h in zip(scopes, holes, strict=True)]
    if any(row not in clauses for row in rows):
        raise ValueError("the component selects an unknown signed old clause")
    preferred = {v: center[v] for v in ordered_sites}
    support = SharedRightCharacters(rows, preferred).right_labels(scopes)
    return DomainSection(holes, component, labels, support, odd_word_at_points(labels, support))


def signed_scope_inputs(original, relations, supports, repetitions):
    """Match each observed bank roster to the signed old axes on exactly that right question."""
    _, measured = bank_scopes(supports)
    clauses = {tuple(sorted(row, key=abs)) for row in original.clauses}
    for axes, (indices, _), (sites, incident, local) in zip(original.local_axes, relations, measured, strict=True):
        if indices != incident:
            raise ValueError("the signed axes and bank graph have different query rosters")
        columns = {abs(v): (k, int(v < 0)) for k, v in axes}
        if len(axes) != 3*repetitions or len(columns) != len(axes) or any(
                not 0 <= k < len(local) for k, _ in axes):
            raise ValueError("invalid dictator axis in the repeated old question")
        scopes = sorted({tuple(map(abs, row)) for row in clauses if all(abs(v) in columns for v in row)})
        if len(scopes) != repetitions or len({v for scope in scopes for v in scope}) != len(columns):
            raise ValueError("expected disjoint old triples on the right question")
        yield sites, local, columns, scopes, clauses


def complete_exclusive_exterior(original, relations, center, supports, *, repetitions):
    """Use the actual received bank graph and the old axes, with no domain-to-name dictionary."""
    result = {}
    for sites, local, columns, scopes, clauses in signed_scope_inputs(original, relations, supports, repetitions):
        d, q, size, budget, required = scope_parameters(len(sites), repetitions)
        if 21*repetitions*2**50 >= 35**repetitions:
            raise ValueError("the stated coarse partial-parity error is too large")
        graph = nx.Graph()
        graph.add_nodes_from(sites)
        for arms in local:
            graph.add_edges_from((a, b) for arm in arms for a, b, _ in arm)
        _, pieces = separate_components(graph, budget, size)
        if result.keys() & sites:
            raise ValueError("distinct right questions share a displayed name")
        result.update(dict.fromkeys(sites, 0))
        appeared = set()
        for piece in pieces:
            if 2*len(piece) < size:
                continue
            section = identify_section(piece, local, columns, scopes, clauses, center, required)
            if section.holes in appeared or len(section.labels) != d:
                raise ValueError("ambiguous large component in the proposed signed chart")
            appeared.add(section.holes)
            result.update(section.bits)
        possibilities = prod(sum(tuple(map(abs, row)) == s for row in clauses) for s in scopes)
        if len(appeared) != possibilities or len(appeared) > q:
            raise ValueError("not all signed domain products have a distinct large component")
    if not result:
        raise ValueError("no complete scope for an exclusive right word")
    return result


def eighth_occurrence_word(rows):
    """Fix each old bit at the smaller conditional mean number of failed occurrences."""
    incident = defaultdict(list)
    for row in rows:
        if len(row) != 3 or len({abs(v) for v in row}) != 3 or 0 in row:
            raise ValueError("the one-eighth seed needs proper signed ternaries")
        for lit in row:
            incident[abs(lit)].append(row)
    word = {}
    for site in sorted(incident):
        costs = []
        for bit in (0, 1):
            word[site] = bit
            price = 0
            for row in incident[site]:
                if all(abs(v) not in word or word[abs(v)] == (v < 0) for v in row):
                    # Eight times the conditional failure probability.
                    price += 1 << sum(abs(v) in word for v in row)
            costs.append(price)
        word[site] = int(costs[1] < costs[0])
    return word


def numbered_exclusive_word(printed, repetitions, old_word=minority_word):
    """Score the existing full entry with the signed component rule and the measured two-domain chart."""
    if type(repetitions) is not int or repetitions < 4:
        raise ValueError("the complete numbered inverse requires at least four repetitions")
    printed = tuple(map(tuple, printed))
    if fits_one_domain(3*len(printed), repetitions):
        best = occurrence_weighted_numbered_word(
            printed, repetitions, old_word, right_from_banks=partial(
                complete_exclusive_exterior, repetitions=repetitions))
    else:
        # No quotient can supply even a single complete mask domain. All later
        # u-dependent entries require that roster before producing any new word.
        best = binary_or_retained_numbered_word(printed, old_word)
    if best[1] == 0:
        return best
    try:
        read = numbered_two_domain_word(printed, old_word)
    except ValueError:
        return best
    for result in read.readouts['exclusive']:
        if result[1] < best[1]:
            best = result
    return best
