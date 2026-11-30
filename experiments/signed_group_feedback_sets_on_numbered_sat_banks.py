"""Return a signed feedback set and complete two native words with its balanced remainder."""

from dataclasses import dataclass
from itertools import product

import networkx as nx

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from cubic_source_contractions import pins_within
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word


def opposition_graph(pairs):
    graph = {}
    for a, b in pairs:
        u, v = abs(a), abs(b)
        if not u or not v or u == v:
            raise ValueError("expected distinct nonzero exterior sites")
        label = 1 ^ (a < 0) ^ (b < 0)
        graph.setdefault(u, set()).add((v, label))
        graph.setdefault(v, set()).add((u, label))
    return {v: tuple(sorted(neighbors)) for v, neighbors in graph.items()}


def balanced_coordinates(graph, vertices):
    """Propagate a potential and retain the independent component-flip names."""
    bits, roots = {}, {}
    for root in sorted(vertices):
        if root in bits:
            continue
        bits[root] = 0
        roots[root] = root
        todo = [root]
        while todo:
            u = todo.pop()
            for v, label in graph[u]:
                if v not in vertices:
                    continue
                expected = bits[u] ^ label
                if v in bits:
                    if bits[v] != expected:
                        return None
                else:
                    bits[v] = expected
                    roots[v] = root
                    todo.append(v)
    return bits, roots


def minimum_balancing_set(graph, budget):
    """Return a minimum signed Group FVS up to the cap, or None if it exceeds it."""
    if type(budget) is not int or budget < 0:
        raise ValueError("expected a nonnegative integer budget")
    underlying = nx.Graph()
    underlying.add_nodes_from(graph)
    underlying.add_edges_from((u, v) for u in graph for v, _ in graph[u] if u < v)
    result = frozenset()
    for component in nx.connected_components(underlying):
        if balanced_coordinates(graph, component) is not None:
            continue
        sites = sorted(component)
        index = {v: i for i, v in enumerate(sites)}
        edges = [(index[u], index[v], label) for u in sites for v, label in graph[u] if u < v]
        for cap in range(1, min(budget - len(result), len(sites)) + 1):
            found = pins_within(len(sites), edges, cap)
            if found is not None:
                result = result.union(sites[i] for i in found)
                break
        else:
            return None
    if balanced_coordinates(graph, graph.keys() - result) is None:
        raise ArithmeticError("returned vertices leave a nonzero cycle")
    return result


@dataclass
class BankCompletion:
    deleted: frozenset
    touched_both: tuple
    exterior: dict | None
    pivots: dict | None


def complete_balanced_remainder(rows, graph, deleted):
    """Decide exact common-pivot completion subject to all surviving edge equations."""
    deleted = frozenset(deleted)
    if not deleted <= graph.keys():
        raise ValueError("a deleted site does not occur")
    coordinates = balanced_coordinates(graph, graph.keys() - deleted)
    if coordinates is None:
        raise ValueError("the requested signed remainder is inconsistent")
    gauge, roots = coordinates
    touched = {}
    hits = []
    for p, a, b in rows:
        pivot = abs(p)
        touched.setdefault(pivot, 0)
        if abs(a) in deleted or abs(b) in deleted:
            hits.append((p, abs(a), abs(b), 1 ^ (a < 0) ^ (b < 0)))
            touched[pivot] |= 1 << (p < 0)
    both = tuple(sorted(v for v, mask in touched.items() if mask == 3))
    if not both:
        pivots = {v: int(bool(mask & 1)) for v, mask in touched.items()}
        return BankCompletion(deleted, both, gauge | dict.fromkeys(deleted, 0), pivots)

    sites = sorted(deleted)
    # Pivot and component identifiers come from disjoint original address ranges.
    names = touched.keys() | set(roots.values())
    for assignment in product(range(2), repeat=len(sites)-1):
        fixed = dict(zip(sites, (0, *assignment), strict=True))
        clauses = []
        for p, u, v, label in hits:
            if u in deleted and v in deleted:
                if fixed[u] ^ fixed[v] != label:
                    clauses.append((p, p))
                continue
            fixed_site, free_site = (u, v) if u in deleted else (v, u)
            required_flip = fixed[fixed_site] ^ label ^ gauge[free_site]
            variable = roots[free_site]
            clauses.append((p, variable if required_flip else -variable))
        model = named_two_sat(names, clauses)
        if model is not None:
            exterior = {v: bit ^ model[roots[v]] for v, bit in gauge.items()}
            pivots = {v: model[v] for v in touched}
            return BankCompletion(deleted, both, fixed | exterior, pivots)
    return BankCompletion(deleted, both, None, None)


def literal_pair(printed, rows, decorated, completion):
    if completion.exterior is None:
        return ()
    identity = {abs(v): abs(v) for row in printed for v in row}
    words = []
    for flip in (0, 1):
        exterior = {v: bit ^ flip for v, bit in completion.exterior.items()}
        raw = completion.pivots | exterior
        word, _ = lift_literal_word(printed, rows, decorated, identity, raw, 0)
        words.append(word)
    return tuple(words)


def received_feedback_pair(printed, budget):
    """Read every clause, find an actual minimum deletion, and try that deletion."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    graph = opposition_graph((a, b) for _, a, b in source.rows)
    deleted = minimum_balancing_set(graph, budget)
    if deleted is None:
        return None, ()
    completion = complete_balanced_remainder(source.rows, graph, deleted)
    return completion, literal_pair(printed, source.rows, decorated, completion)
