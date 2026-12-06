"""Recognize shared folded names by distinct-neighbor bounds on received left predicates."""

from collections import defaultdict
from dataclasses import dataclass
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


def transverse_probe_axes(scopes, *, all_probes=False):
    """Transverse spanning tree on the bit positions and one odd transverse parity."""
    if len(scopes) < 3 or any(len(s) != 3 for s in scopes):
        raise ValueError("the separating parity panel needs at least three triples")
    if all_probes:
        for t in (2, 3):
            for blocks in combinations(scopes, t):
                yield from product(*blocks)
        return
    root = scopes[0][0]
    for block in scopes[1:]:
        for v in block:
            yield root, v
    for v in scopes[0][1:]:
        yield v, scopes[1][0]
    yield root, scopes[1][0], scopes[2][0]


def xor_bank_probes(local, columns, scopes, union, *, all_probes=False):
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
    for axes in transverse_probe_axes(scopes, all_probes=all_probes):
        cut = 0
        for v in axes:
            cut ^= literal_values[v]
        k = at.get(min(cut, all_bits ^ cut))
        if k is None:
            raise ValueError("a required transverse XOR is missing from the signed union table")
        yield k, (7**u + 7**(u-len(axes)))//2


def adjacent_domains(graph, exclusive):
    """Retain every exclusive domain actually witnessed by a neighbor of each other name."""
    return {v: frozenset([exclusive[v]]) if v in exclusive else
            frozenset(exclusive[w] for w in graph[v] if w in exclusive) for v in graph}


@dataclass
class ExactScopeRead:
    witnesses: dict
    sections: dict
    incidence: dict


def read_exact_scope(sites, local, columns, scopes, clauses, center, union):
    """Label every membership of every unindexed address on the complete measured scope."""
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
    if set(graph) != set(sites):
        raise ValueError("a received edge leaves its right question")
    result = {}
    exclusive = {}
    for vertices in nx.connected_components(graph.subgraph(set(sites) - selected.keys())):
        piece = tuple(sorted(vertices))
        section = identify_section(piece, local, columns, scopes, clauses, center, len(piece))
        if section.holes in result:
            raise ValueError("two exclusive components selected the same old signed product")
        result[section.holes] = section
        exclusive.update(dict.fromkeys(piece, section.holes))
    expected = 1
    for scope in scopes:
        expected *= sum(tuple(map(abs, row)) == scope for row in clauses)
    if len(result) != expected:
        raise ValueError("the recovered component labels do not cover the known signed products")
    incidence = adjacent_domains(graph, exclusive)
    if any(len(incidence[v]) < 2 for v in selected):
        raise ValueError("a shared mask lacks exclusive neighbors in two signed domains")
    return ExactScopeRead(selected, result, incidence)


def exact_scope_sections(sites, local, columns, scopes, clauses, center, union):
    """Return the signed degree witnesses and exclusive sections on a complete scope."""
    read = read_exact_scope(sites, local, columns, scopes, clauses, center, union)
    return read.witnesses, read.sections
