"""Find independent affine constraints sufficient for old ternary clause scopes."""

from collections import defaultdict
from dataclasses import dataclass, field
from itertools import product

import networkx as nx

from css_regular_recognition import linear_solve
from reading_signed_occurrence_counts_from_folded_sat_banks import read_weighted_original
from tolerant_qhorn_charts_for_the_recovered_sat_clauses import nearest_scope_choices
from tutte_matching_blocks import independent_transversal


def separating_parities(holes):
    """Return the nonconstant parity equations excluding all forbidden corners."""
    options = []
    for mask in range(1, 8):
        values = {(mask & corner).bit_count() % 2 for corner in holes}
        if len(values) == 1:
            options.append((mask, 1 ^ values.pop()))
    return options


@dataclass
class ParityWord:
    word: dict
    omitted: tuple
    repair_incidence: int
    unary_high: int
    repeated_low: int
    equations: dict = field(default_factory=dict)


def read_scopes(counts):
    totals = defaultdict(int)
    excluded = defaultdict(set)
    incident = defaultdict(set)
    for row, count in counts.items():
        ordered = sorted(row, key=abs)
        names = tuple(map(abs, ordered))
        if len(set(names)) != 3 or len(row) != 3 or count < 1:
            raise ValueError("expected proper ternary signed clause multiplicities")
        totals[names] += count
        excluded[names].add(sum((literal < 0) << i for i, literal in enumerate(ordered)))
        for v in names:
            incident[v].add(names)
    if not incident or any(sorted(totals[s] for s in pair) != [2, 3] for pair in incident.values()):
        raise ValueError("every old site must belong to one two-occurrence and one three-occurrence scope")
    return totals, excluded, incident


def two_scope_word(counts):
    totals, excluded, incident = read_scopes(counts)
    scopes = sorted(totals)
    digits = {v: i for i, v in enumerate(sorted(incident))}
    groups = []
    unary_high = repeated_low = 0
    for scope in scopes:
        options = separating_parities(excluded[scope])
        if totals[scope] == 3:
            unary_high += all(mask.bit_count() == 1 for mask, _ in options)
        else:
            neighbors = set.union(*(incident[v] for v in scope)) - {scope}
            repeated_low += len(neighbors) < 3
        menus = []
        for mask, rhs in options:
            vector = sum(1 << digits[v] for k, v in enumerate(scope) if mask >> k & 1)
            menus.append((vector, (vector, rhs)))
        groups.append(menus)
    chosen = independent_transversal([], groups, partial=True)
    solution = linear_solve(chosen.values())
    if solution is None:
        raise ArithmeticError("independent parity rows were inconsistent")
    word = {v: solution >> k & 1 for v, k in digits.items()}
    omitted = tuple(scope for j, scope in enumerate(scopes) if j not in chosen)
    missed = [scope for scope in scopes
              if sum(word[v] << k for k, v in enumerate(scope)) in excluded[scope]]
    if not set(missed).issubset(omitted) or len(omitted) > (unary_high+repeated_low)//2:
        raise ArithmeticError("the selected parities violate the two-scope rank bound")
    equations = {
        scopes[j]: (tuple(v for v in scopes[j] if row >> digits[v] & 1), rhs)
        for j, (row, rhs) in chosen.items()
    }
    return ParityWord(word, omitted, sum(totals[scope] for scope in missed), unary_high, repeated_low,
                      equations)


def allowed_slice(scope, holes, site, bit):
    k = scope.index(site)
    return {tuple(corner >> j & 1 for j in range(3) if j != k) for corner in range(8)
            if corner not in holes and corner >> k & 1 == bit}


def minimize_cycle(steps):
    """The last edge returns to the first variable. Recover an exact minimum by backtracking."""
    best = None
    for start in (0, 1):
        price = {start: 0}
        previous = []
        for _, _, table in steps:
            costs = [min((p+table[a, b], a) for a, p in price.items()) for b in (0, 1)]
            price = {b: costs[b][0] for b in (0, 1)}
            previous.append([arg for _, arg in costs])
        values = {}
        after = start
        for (a, _, _), choices in zip(reversed(steps), reversed(previous), strict=True):
            after = choices[after]
            values[a] = after
        if best is None or price[start] < best[0]:
            best = price[start], values
    return best


def residual_cycles(incident, pinned):
    used = set()
    for root, ends in incident.items():
        if root in pinned or ends <= used:
            continue
        steps = []
        v = root
        while available := incident[v] - used:
            scope = min(available)
            w, = (a for a in scope if a != v and a not in pinned)
            steps.append((v, scope, w))
            used.add(scope)
            v = w
        if v != root:
            raise ArithmeticError("an unpinned component does not close")
        yield steps


def matching_word(counts):
    totals, excluded, incident = read_scopes(counts)
    graph = nx.Graph()
    for v, ends in incident.items():
        low, high = sorted(ends, key=totals.get)
        choices = []
        for bit in (0, 1):
            upper = allowed_slice(high, excluded[high], v, bit)
            if len(upper) < 3:
                continue
            lower = allowed_slice(low, excluded[low], v, bit)
            bad = any(len({pair[k] for pair in lower}) < 2 for k in (0, 1))
            choices.append((int(bad), -len(upper), v, bit))
        choice = min(choices)
        if not graph.has_edge(low, high) or choice < graph[low][high]["choice"]:
            graph.add_edge(low, high, weight=choice[0], choice=choice)
    matching = nx.min_weight_matching(graph, weight="weight")
    if 2*len(matching) != len(totals):
        raise ArithmeticError("the cubic bipartite graph lacks a perfect matching")
    word = {}
    bad_low = 0
    for low, high in matching:
        charge, _, v, bit = graph[low][high]["choice"]
        word[v] = bit
        bad_low += charge
    pins = dict(word)
    loss = 0
    for cycle in residual_cycles(incident, pins):
        steps = []
        for v, scope, w in cycle:
            fixed, = (a for a in scope if a in pins)
            allowed = allowed_slice(scope, excluded[scope], fixed, pins[fixed])
            if v > w:
                allowed = {(y, x) for x, y in allowed}
            table = {(x, y): totals[scope]*((x, y) not in allowed) for x, y in product(range(2), repeat=2)}
            steps.append((v, w, table))
        cost, assignment = minimize_cycle(steps)
        loss += cost
        word.update(assignment)
    if loss > 2*bad_low:
        raise ArithmeticError("the residual cycle cost exceeded the charged low scopes")
    return word, loss, bad_low


def best_component_words(counts):
    _, _, incident = read_scopes(counts)
    graph = nx.Graph()
    for ends in incident.values():
        graph.add_edge(*ends)
    result = {}
    prices = []
    for component in nx.connected_components(graph):
        local = {row: count for row, count in counts.items() if tuple(sorted(map(abs, row))) in component}
        word, cost, _ = matching_word(local)
        if cost:
            parity = two_scope_word(local)
            if parity.repair_incidence < cost:
                cost, word = parity.repair_incidence, parity.word
        result.update(word)
        prices.append((cost, sum(local.values())))
    return result, prices


def native_two_scope_word(printed):
    source, relations, original, counts = read_weighted_original(printed)
    word, prices = best_component_words(counts)
    labels = nearest_scope_choices(original, word, relations)
    raw = {}
    for label, (_, witnesses) in zip(labels, relations, strict=True):
        raw.update(witnesses[label])
    native, lost = source.lift_with_loss(raw)
    return native, lost, prices
