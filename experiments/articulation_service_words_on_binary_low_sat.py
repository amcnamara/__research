"""Construct binary-low SAT words using maximal high masks shared across service blocks."""

from collections import Counter, defaultdict
from itertools import product

import networkx as nx

from binary_low_services_on_numbered_sat import BinaryLowSource
from implication_pair_selection import solve_binary
from matched_components_at_the_clause_cutoff import maximum_matching


def service_slots(masks):
    """Transversal slots for the downward closure, or None for a genuine fork."""
    if len(masks) == 1:
        return tuple(port for port in (1, 2, 4) if port & masks[0])
    if len(masks) == 3:
        assert set(masks) == {3, 5, 6}
        return (7, 7)
    a, b = masks
    if a & b:
        return (a & b, a ^ b)
    if a.bit_count() == b.bit_count() == 1:
        return (a | b,)
    return None


def matched_modes(ends, options):
    slots = {h: service_slots(masks) for h, masks in options.items()}
    incidence = {}
    for low, endpoints in ends.items():
        incidence[low] = {(h, i): port for h, port in endpoints
                          for i, slot in enumerate(slots[h]) if slot & port}
    matched, _ = maximum_matching(ends, incidence)
    if len(matched) != len(ends):
        return None
    required = Counter()
    for low, slot in matched.items():
        required[slot[0]] |= incidence[low][slot]
    return {h: next(mask for mask in masks if required[h] & ~mask == 0)
            for h, masks in options.items()}


def binary_modes(ends, options):
    ids = {h: i for i, h in enumerate(options, 1)}
    clauses = []
    for endpoints in ends.values():
        literals = []
        for h, port in endpoints:
            masks = options[h]
            if all(mask & port for mask in masks):
                break
            if masks[0] & port:
                literals.append(-ids[h])
            elif masks[-1] & port:
                literals.append(ids[h])
        else:
            if not literals:
                return None
            clauses.append((literals[0], literals[-1]))
    truth = solve_binary(len(ids), clauses)
    if truth is None:
        return None
    return {h: masks[-1] if ids[h] in truth else masks[0] for h, masks in options.items()}


def fit_block(ends, options, budget):
    forks = [h for h, masks in options.items() if service_slots(masks) is None]
    triples = [h for h, masks in options.items() if len(masks) == 3]
    matching_cost, binary_cost = 2**len(forks), 3**len(triples)
    if min(matching_cost, binary_cost) > budget:
        raise ValueError("both block enumeration costs exceed the trial budget")
    if matching_cost <= binary_cost:
        pinned, solve = forks, matched_modes
    else:
        pinned, solve = triples, binary_modes
    for selected in product(*(options[h] for h in pinned)):
        current = options | {h: (mask,) for h, mask in zip(pinned, selected)}
        modes = solve(ends, current)
        if modes is not None:
            return modes
    return None


def block_service_word(counts, trial_budget=None, *, solve_block=fit_block):
    """Return a perfect old word or None for infeasibility. Raise on an over-budget block."""
    source = BinaryLowSource(Counter(counts))
    budget = len(source.lows) + 1 if trial_budget is None else trial_budget
    if budget < 1:
        raise ValueError("expected a positive trial budget")
    graph = nx.Graph()
    graph.add_nodes_from(source.highs)
    edge_rows = defaultdict(dict)
    for low, endpoints in source.ends.items():
        (a, _), (b, _) = endpoints
        if a == b:
            raise ValueError("expected simple low/high incidence")
        graph.add_edge(a, b)
        edge_rows[frozenset((a, b))][low] = endpoints

    # High nodes are triples of site names. Block nodes are integer indices.
    forest = nx.Graph()
    forest.add_nodes_from(source.highs)
    rows = {}
    for block, edges in enumerate(nx.biconnected_component_edges(graph)):
        rows[block] = {}
        for a, b in edges:
            rows[block].update(edge_rows[frozenset((a, b))])
            forest.add_edges_from(((block, a), (block, b)))

    chosen = {}
    for component in nx.connected_components(forest):
        root = next(h for h in component if h in source.highs)
        tree = nx.bfs_tree(forest, root)
        order = list(nx.topological_sort(tree))
        allowed, witnesses = {}, {}
        for node in reversed(order):
            if node in source.highs:
                allowed[node] = tuple(mask for mask in source.highs[node].maximal
                                      if all(mask in witnesses[b] for b in tree[node]))
                if not allowed[node]:
                    return None
                continue
            parent, = tree.predecessors(node)
            options = {h: allowed[h] for h in tree[node]}
            witnesses[node] = {}
            for mask in source.highs[parent].maximal:
                modes = solve_block(rows[node], options | {parent: (mask,)}, budget)
                if modes is not None:
                    witnesses[node][mask] = modes
        chosen[root] = allowed[root][0]
        for node in order:
            if node in witnesses:
                parent, = tree.predecessors(node)
                chosen.update(witnesses[node][chosen[parent]])
    word = source.fill(chosen)
    if source.cost(word):
        raise ArithmeticError("a reconstructed block word failed an old clause")
    return word


def articulation_numbered_word(printed, repetitions):
    """Lift through the signed overlap inverse and score the returned private bits."""
    from reading_union_labels_on_punctured_folded_sat_scopes import overlap_numbered_word

    def choose(rows):
        word = block_service_word(rows)
        if word is None:
            raise ValueError("infeasible old service problem on this chart")
        return word

    return overlap_numbered_word(printed, repetitions, old_word=choose)
