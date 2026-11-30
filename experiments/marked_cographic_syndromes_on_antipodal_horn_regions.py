"""Choose signed two-point orientations by the exact cost of odd requests."""

from collections import Counter
from dataclasses import dataclass

import networkx as nx

from clause_transversals_from_signed_horn_region_queries import NominationRegions
from excluded_normal_minors import dual_columns
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges, indices
from recovering_two_nomination_modes_from_signed_horn_pins import recovered_boxes
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns


@dataclass(frozen=True)
class OddPrice:
    baseline: dict
    weights: dict
    columns: dict
    syndrome: int
    baseline_total: int
    request_total: int


def signed_odd_price(requests, costs):
    positives, negatives, columns = Counter(), Counter(), Counter()
    syndrome = 0
    total = 0
    for j, (row, cost) in enumerate(zip(requests, costs, strict=True)):
        if len(row) != 3 or 0 in row or not isinstance(cost, int) or cost <= 0:
            raise ValueError("each signed ternary request needs a positive integer cost")
        odd = 1
        for lit in row:
            counts = positives if lit > 0 else negatives
            counts[abs(lit)] += cost
            columns[abs(lit)] ^= 1 << j
            odd ^= lit < 0
        syndrome |= odd << j
        total += cost
    baseline = {v: int(positives[v] < negatives[v]) for v in sorted(columns)}
    weights = {v: abs(positives[v]-negatives[v]) for v in baseline}
    for v, bit in baseline.items():
        if bit:
            syndrome ^= columns[v]
    lower = sum(min(positives[v], negatives[v]) for v in baseline)
    return OddPrice(baseline, weights, dict(columns), syndrome, lower, total)


def marked_cographic_word(price, recognizer=None):
    """Contract all free orientations, then find a cheapest cut containing the new edge."""
    def cut_support(columns, weights):
        dual = dual_columns(columns)
        edges = graphic_edges(dual, max(dual, default=0).bit_length(), recognizer)
        if edges is None or edges[-1][0] == edges[-1][1]:
            return None
        a, b = edges[-1]
        graph = nx.Graph()
        graph.add_nodes_from((a, b))
        for weight, (x, y) in zip(weights, edges[:-1], strict=True):
            if x != y:
                amount = graph.get_edge_data(x, y, {}).get("capacity", 0)
                graph.add_edge(x, y, capacity=amount+weight)
        _, (shore, _) = nx.minimum_cut(graph, a, b)
        return [i for i,(x,y) in enumerate(edges[:-1]) if (x in shore) != (y in shore)]

    return paid_orientation_word(price, cut_support)


def paid_orientation_word(price, optimum_support):
    """Keep a back substitution for free columns while the labelled paid problem is solved."""
    changes = minimum_paid_changes(price.columns, price.weights, price.syndrome, optimum_support)
    if changes is None:
        return None
    changed, weight = changes
    word = {v: bit ^ (v in changed) for v, bit in price.baseline.items()}
    difference = price.baseline_total+weight-price.request_total
    if difference < 0 or difference % 2:
        raise ArithmeticError("an odd solution has an impossible weighted true count")
    return word, difference//2, weight


def minimum_paid_changes(column_map, weights, target, optimum_support):
    free = [v for v,w in weights.items() if not w]
    paid = [v for v,w in weights.items() if w]
    cols = [column_map[v] for v in free+paid]
    standard, _ = standard_columns(cols+[target])
    free_part = standard[:len(free)]
    free_rank = max(free_part, default=0).bit_length()
    paid_part = standard[len(free):-1]
    syndrome = standard[-1]
    changed = set()
    if syndrome >> free_rank:
        columns = [v >> free_rank for v in paid_part+[syndrome]]
        support = optimum_support(columns, [weights[v] for v in paid])
        if support is None:
            return None
        for i in support:
            changed.add(paid[i])
            syndrome ^= paid_part[i]
    if syndrome >> free_rank:
        raise ArithmeticError("the marked cut missed its original syndrome")
    units = {col: v for v, col in zip(free, free_part) if col.bit_count() == 1}
    changed.update(units[1 << j] for j in indices(syndrome))
    return changed, sum(weights[v] for v in changed)


def mandatory_literals(system, boxes):
    """Index complementary point pairs and the independent coordinates of full cubes."""
    literals = {}
    name = 0
    for (ports, _), faces in zip(system.regions, boxes, strict=True):
        if len(faces) == 1 and not any(faces[0]):
            continue
        if len(faces) != 2:
            raise ValueError("expected free ports or two complementary point modes")
        high, low = faces[1]
        if (low, high) != faces[0] or high | low != set(ports):
            raise ValueError("the recovered port modes are not complementary points")
        name += 1
        for v in ports:
            literals[v] = name if v in high else -name
    for v in sorted(system.center.keys()-literals.keys()):
        name += 1
        literals[v] = name
    return literals


def cographic_nomination_word(tables, *, rows=None, recognizer=None):
    return priced_nomination_word(tables, rows, lambda p: marked_cographic_word(p, recognizer))


def priced_nomination_word(tables, rows, solver):
    if rows is not None:
        rows = tuple(rows)
    system = NominationRegions(tables, rows=rows)
    boxes, calls = recovered_boxes(system)
    if boxes is None:
        return None
    literals = mandatory_literals(system, boxes)
    requests = [tuple(literals[v] for v in scope) for scope in system.colors]
    costs = [1]*len(requests)
    if rows is not None:
        counts = Counter(tuple(sorted(row, key=abs)) for row in rows)
        costs = [counts[tuple(v if system.center[v] else -v for v in sorted(scope))]
                 for scope in system.colors]
    price = signed_odd_price(requests, costs)
    solution = solver(price)
    if solution is None:
        return None
    orientations, lost, weight = solution
    chosen = {v for v, lit in literals.items() if orientations[abs(lit)] ^ (lit < 0)}
    actual = [len(set(scope) & chosen) for scope in system.colors]
    if any(t % 2 != 1 for t in actual) or sum(c for c,t in zip(costs, actual) if t == 3) != lost:
        raise ArithmeticError("the cost of the signed odd word differs from the literal loss")
    word = system.pins(system.center, chosen)
    for ports, region in system.regions:
        inside = region.solve(system.pins(ports, chosen))
        if inside is None:
            raise ArithmeticError("the mandatory orientation has no Horn extension")
        word.update(inside)
    return word, lost, (len(requests), len(orientations), calls, weight)
