"""Fold indexed three-shore choices forced equal by binary parity, then solve read-two rows."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product

import networkx as nx

from matching_projected_tables_on_numbered_sat_squares import matching_bits, maximal_tables
from pair_multiplicities_and_nearest_profiles_on_compact_sat_matchings import maximum_pair_support
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, buckets
from visible_sharing import kernel_basis


@dataclass
class KernelDecision:
    status: str
    selected: set | None
    dimension: int
    classes: int
    constraints: int
    max_uses: int


def incidence_rows(triples, q):
    rows = []
    for coordinate in range(3):
        groups = buckets(triples, range(len(triples)), coordinate)
        if set(groups) != set(range(q)) or any(len(es) != 3 for es in groups.values()):
            raise ValueError("expected three cubic shores")
        rows.extend(tuple(edges) for edges in groups.values())
    return rows


def kernel_signatures(triples, q):
    rows = incidence_rows(triples, q)
    masks = [sum(1 << e for e in row) for row in rows]
    basis = kernel_basis(masks, len(triples))
    signatures = [0]*len(triples)
    for i, direction in enumerate(basis):
        while direction:
            bit = direction & -direction
            signatures[bit.bit_length()-1] |= 1 << i
            direction ^= bit
    return rows, signatures, len(basis)


def exact_one_tests(rows, names, pins):
    tests = {(name,): {(value,)} for name,value in pins.items()}
    for row in rows:
        labels = [names[e] for e in row]
        scope = tuple(sorted(set(labels)))
        weights = [labels.count(v) for v in scope]
        allowed = {b for b in product((0, 1), repeat=len(scope))
                   if sum(w*x for w, x in zip(weights, b, strict=True)) == 1}
        tests[scope] = tests.get(scope, allowed) & allowed
    return tests


def match_exact_one_tests(rows, names, dimension, tests):
    class_count = len(set(names))
    try:
        reduced = maximal_tables(tests)
    except ValueError as exc:
        if str(exc) not in {"empty projected Boolean table", "inconsistent joined Boolean table"}:
            raise
        return KernelDecision("infeasible", None, dimension, class_count, len(tests), 0)
    occurrences = Counter(v for scope in reduced for v in scope)
    max_uses = max(occurrences.values(), default=0)
    stats = dimension, class_count, len(reduced), max_uses
    if max_uses > 2:
        return KernelDecision("above two uses", None, *stats)
    try:
        word = matching_bits(class_count, tests)
    except ValueError as exc:
        if "no perfect matching" not in str(exc):
            raise
        return KernelDecision("infeasible", None, *stats)
    selected = {e for e, v in enumerate(names) if word[v]}
    if any(sum(e in selected for e in row) != 1 for row in rows):
        raise AssertionError("the folded matching failed an original three-shore equation")
    return KernelDecision("perfect", selected, *stats)


def matching_from_signatures(rows, signatures, dimension, *, fixed_one):
    classes = {s: i for i, s in enumerate(sorted(set(signatures)), 1)}
    names = [classes[s] for s in signatures]
    pins = {classes[fixed_one]:1} if fixed_one is not None and fixed_one in classes else {}
    return match_exact_one_tests(rows, names, dimension, exact_one_tests(rows,names,pins))


def kernel_matching(q, triples):
    rows, signatures, dimension = kernel_signatures(triples, q)
    return matching_from_signatures(rows, signatures, dimension, fixed_one=0)


def rational_matching(q, triples):
    """Price the same read-two test after exact rational affine equality elimination."""
    from sympy import QQ
    from sympy.polys.matrices import DomainMatrix

    rows = incidence_rows(triples, q)
    entries = {(i,e):QQ.one for i,row in enumerate(rows) for e in row}
    matrix = DomainMatrix.from_dok(entries, (len(rows),len(triples)), QQ)
    basis = matrix.nullspace()
    columns = [[] for _ in triples]
    for (i,e), value in sorted(basis.to_dok().items()):
        columns[e].append((i,value))
    signatures = list(map(tuple,columns))
    if () in signatures:
        # Uniform 1/3 satisfies the rational equations, so any fixed coordinate is fractional.
        return KernelDecision("infeasible", None, basis.shape[0], len(set(signatures)), len(rows), 0)
    return matching_from_signatures(rows, signatures, basis.shape[0], fixed_one=None)


def compact_kernel_word(received, *, solver=kernel_matching):
    model = RainbowSource(received)
    decision = solver(model.q, model.triples)
    if decision.selected is None:
        return decision, None
    word = model.old_word(decision.selected)
    if any(not any(word[abs(lit)] == (lit > 0) for lit in row) for row in model.source.rows):
        raise AssertionError("the recovered cover failed a signed source clause")
    return decision, word


def best_subset_on_pair(model, a, b, support):
    """Minimize the common-label cost over every subset of a fixed perfect pairing's triples."""
    third = 3-a-b
    graph = nx.Graph()
    pair_nodes = set()
    marginal_costs = (0,1,3) if third == 2 else (0,1,1)
    for e in sorted(support):
        row = model.triples[e]
        node = ("pair",row[a])
        pair_nodes.add(node)
        for slot, cost in enumerate(marginal_costs):
            graph.add_edge(node, ("slot",row[third],slot), weight=-cost, edge=e)
        if third == 2:
            graph.add_edge(node, ("skip",row[a]), weight=-2, edge=None)
    matching = nx.max_weight_matching(graph,maxcardinality=True)
    if len(matching) != model.q or len(pair_nodes) != model.q:
        raise ValueError("the support must contain a whole projected perfect pairing")
    chosen = {graph[u][v]["edge"] for u,v in matching}
    chosen.discard(None)
    cost = -sum(graph[u][v]["weight"] for u,v in matching)
    if model.label_price(chosen) != cost:
        raise AssertionError("slot assignment disagreed with original signed common-label distance")
    return cost, chosen


def best_restricted_word(received):
    model = RainbowSource(received)
    best = None
    for a,b in combinations(range(3),2):
        support = maximum_pair_support(model.triples,a,b)
        if support is None:
            continue
        cost, chosen = best_subset_on_pair(model,a,b,support)
        if best is None or cost < best[0]:
            best = cost, (a,b), chosen
    if best is None:
        return None, None
    return best, model.old_word(best[-1],pay=False)
