"""Recognize shared folded names by distinct-neighbor bounds on received left predicates."""

from collections import defaultdict
from itertools import combinations, product

import networkx as nx

from reading_exclusive_domains_on_the_complete_folded_sat_display import identify_section


def degree_witnesses(arms, optional_sizes, site_count):
    """A count above the single-domain cap certifies sharing on the measured signed arm."""
    if len(arms) != 2 or len(optional_sizes) != 2 or site_count < 1:
        raise ValueError("expected both signed arms and a nonempty displayed roster")
    witnesses = {}
    for side, (arm, optional) in enumerate(zip(arms, optional_sizes, strict=True)):
        if type(optional) is not int or optional < 0:
            raise ValueError("invalid optional cardinality")
        if optional >= site_count.bit_length():
            continue
        bound = (1 << optional) - 1
        neighbors = defaultdict(set)
        for a, b, _ in arm:
            if a != b:
                neighbors[a].add(b)
                neighbors[b].add(a)
        for v, adjacent in neighbors.items():
            if len(adjacent) > bound:
                witnesses[v] = side, bound, len(adjacent)
    return witnesses


def xor_bank_probes(local, columns, scopes, union):
    """Look up two- and three-block XORs by their received evaluations on the union."""
    labels = sorted(union)
    if not labels or any(len(p) != len(local) for p in labels):
        raise ValueError("missing union evaluation vectors")
    all_bits = (1 << len(labels)) - 1
    cuts = [sum(p[k] << j for j, p in enumerate(labels)) for k in range(len(local))]
    at = {}
    for k, cut in enumerate(cuts):
        at.setdefault(min(cut, all_bits ^ cut), k)
    literal_values = {v: cuts[k] ^ (all_bits if gauge else 0) for v, (k, gauge) in columns.items()}
    u = len(scopes)
    for t in (2, 3):
        for blocks in combinations(scopes, t):
            for axes in product(*blocks):
                cut = 0
                for v in axes:
                    cut ^= literal_values[v]
                k = at.get(min(cut, all_bits ^ cut))
                if k is None:
                    raise ValueError("a required transverse XOR is missing from the signed union table")
                yield k, (7**u + 7**(u-t))//2


def exact_scope_sections(sites, local, columns, scopes, clauses, center, union):
    """Find every shared name and assemble one signed section per exclusive component."""
    u = len(scopes)
    if u < 3 or len(columns) != 3*u or set(columns) != {v for s in scopes for v in s}:
        raise ValueError("the exact two- and three-block probe requires disjoint old triples")
    if 7**u > len(sites).bit_length():
        raise ValueError("the complete signed product cannot fit this mask roster")
    selected = {}
    probes = set(xor_bank_probes(local, columns, scopes, union))
    for k, cap in sorted(probes):
        for v, evidence in degree_witnesses(local[k], (cap, cap), len(sites)).items():
            selected.setdefault(v, (k, *evidence))
    graph = nx.Graph()
    graph.add_nodes_from(sites)
    for arms in local:
        graph.add_edges_from((a, b) for arm in arms for a, b, _ in arm if a != b)
    graph.remove_nodes_from(selected)
    result = {}
    for vertices in nx.connected_components(graph):
        piece = tuple(sorted(vertices))
        section = identify_section(piece, local, columns, scopes, clauses, center, len(piece))
        if section.holes in result:
            raise ValueError("two exclusive components selected the same old signed product")
        result[section.holes] = section
    expected = 1
    for scope in scopes:
        expected *= sum(tuple(map(abs, row)) == scope for row in clauses)
    if len(result) != expected:
        raise ValueError("the recovered component labels do not cover the known signed products")
    return selected, result
