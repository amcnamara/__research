"""Separate received right-name components and identify their allowed points by signed arms."""

from dataclasses import dataclass
from itertools import combinations

import networkx as nx

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from identifying_left_queries_from_opposite_folded_banks import consistent
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from odd_right_characters_from_recovered_signed_sat_domains import odd_word_at_points
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, local_word, odd_representation
from reading_signed_sat_multiplicities_with_two_calibrated_banks import (
    MeasuredPacket, exterior_at_local_labels, occurrence_edges,
)
from reading_union_labels_on_punctured_folded_sat_scopes import large_partial_solution
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def separate_components(graph, budget, cap):
    """Search deletions in a fixed received order, retaining every connected component."""
    if cap < 1 or budget < 0:
        raise ValueError("invalid component size or deletion budget")
    order = sorted(graph, key=lambda v: (-graph.degree(v), v))
    for size in range(min(budget, len(order)) + 1):
        for removed in combinations(order, size):
            left = graph.subgraph(graph.nodes - set(removed))
            parts = tuple(sorted((tuple(sorted(p)) for p in nx.connected_components(left))))
            if all(len(p) <= cap for p in parts):
                return removed, parts
    raise ValueError("no bounded deletion gives the requested component cap")


def partial_word(component, edges, required):
    """Return a parity potential on a large induced subset, and its actual retained roster."""
    if not 1 <= required <= len(component):
        return None
    edges = tuple(edges)
    for size in range(len(component) - required + 1):
        for removed in combinations(component, size):
            keep = set(component) - set(removed)
            word = consistent((e for e in edges if e[0] in keep and e[1] in keep), sorted(keep))
            if word is not None:
                return word
    return None


@dataclass
class NamedDomainRead:
    axes: tuple
    triangles: tuple
    component_holes: dict
    shared: tuple
    points: dict
    union: set
    selected: dict
    readouts: dict


def numbered_two_domain_word(printed):
    """Read an overlapping pair of three-site parity charts from numbered signed clauses."""
    printed = tuple(map(tuple, printed))
    record, decorated = record_from_native(printed)
    stars = {s.pivot: record.rows[30*i:30*(i+1)] for i, s in enumerate(record.stars)}
    sites = {abs(v) for _, a, b in record.rows for v in (a, b)}
    by_edge, markers, counts, triangles, anchors, _, _, larger = occurrence_edges(
        stars, {v: (v, 0) for v in sites})
    if len(larger) != 1 or len(larger[0]) != 7:
        raise ValueError("expected a single overlapping seven-site chart")
    scope = larger[0]
    target = []
    pads = []
    for edge, rows in by_edge.items():
        if edge in markers:
            continue
        if len(rows) != 1:
            raise ValueError("each nonmarker pair needs a unique signed constraint")
        r = rows[0]
        if edge[0] in scope:
            if r.owner not in anchors or edge[1] not in scope:
                raise ValueError("unidentified left selector on a target edge")
            _, v, shift = anchors[r.owner]
            target.append((*edge, 1 ^ r.parity, v, r.bank ^ shift))
        else:
            pads.append((edge, r.parity))
    axes = tuple(sorted({v for _, _, _, v, _ in target}))
    clauses = [row for row in counts if tuple(map(abs, row)) == axes]
    if len(axes) != 3 or len(clauses) != 2:
        raise ValueError("the common unsigned old triple needs two signed occurrences")
    graph = nx.Graph((a, b) for a, b, *_ in target)
    shared, pieces = separate_components(graph, 1, 4)
    if len(shared) != 1 or sorted(map(len, pieces)) != [3, 3]:
        raise ValueError("the received separator did not isolate both triangles")
    by_point = {y: [(a, b, h) for a, b, h, v, side in target if ((y >> axes.index(v)) & 1) == side]
                for y in range(8)}
    # Apply the existing existential punctured-union primitive on the same chart.
    union = {y for y, edges in by_point.items() if large_partial_solution(scope, edges, 1, 3)}
    center = {v: 1 ^ bit for v, bit in majority_word(counts.elements()).items()}
    model = SharedRightCharacters(tuple(counts.elements()), center)
    center_point = local_word(axes, center)
    if center_point != local_word(axes, model.word):
        raise ValueError("expected an unpatched old center")
    packet = MeasuredPacket(counts, {}, tuple(triangles), (), tuple(pads))
    base = exterior_at_local_labels(packet, center)
    expected_holes = {sum((v < 0) << j for j, v in enumerate(row)) for row in clauses}
    common = set(range(8)) - expected_holes
    section = dict(base)
    common_section = dict(base)
    for v in shared:
        section[v] = common_section[v] = 0
    holes, points, selected = {}, {}, {}
    for piece in pieces:
        table = {y: val for y, edges in by_point.items() if (val := partial_word(piece, edges, len(piece))) is not None}
        missing = set(range(8)) - table.keys()
        if len(missing) != 1 or not missing <= expected_holes:
            raise ValueError("the component does not identify a signed old occurrence")
        hole = missing.pop()
        holes.update(dict.fromkeys(piece, hole))
        points[piece] = table
        chosen = odd_representation(set(table), center_point)
        selected[piece] = chosen
        section.update(odd_word_at_points(table, chosen))
        common_section.update(odd_word_at_points(table, odd_representation(common, center_point)))
    if set(holes.values()) != expected_holes:
        raise ValueError("the two components have the same signed membership profile")
    identity = {abs(v): abs(v) for row in printed for v in row}
    candidates = {}
    for method, exterior in (('exclusive', section), ('common', common_section)):
        if exterior.keys() != sites:
            raise ValueError("missing an exterior name during the physical backtrace")
        candidates[method] = tuple(complete_literal_word(printed, record.rows, decorated, identity, stars,
                                                        {v: bit ^ flip for v, bit in exterior.items()})
                                   for flip in (0, 1))
    return NamedDomainRead(axes, tuple(triangles), holes, shared, points, union, selected, candidates)
