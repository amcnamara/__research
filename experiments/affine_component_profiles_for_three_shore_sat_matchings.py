"""Acquire achievable color parities on each allowed matching component and lift them."""

from collections import defaultdict
from itertools import combinations, product

import networkx as nx

from affine_product_side_search import bit_rank
from css_regular_recognition import linear_solve
from rainbow_matchings_in_the_compact_sat_source import projection
from three_shore_sat_matching_by_independent_color_parities import MatchingDecision, covered_shores, parity_basis


def component_edges(triples, allowed, first, second):
    graph = nx.Graph()
    graph.add_edges_from((triples[e][first], ~triples[e][second]) for e in sorted(allowed))
    labels = {v: i for i, part in enumerate(nx.connected_components(graph)) for v in part}
    groups = defaultdict(set)
    for e in sorted(allowed):
        groups[labels[triples[e][first]]].add(e)
    return tuple(groups.values())


def color_profile(triples, selected, third):
    mask = 0
    for e in selected:
        mask ^= 1 << triples[e][third]
    return mask


def profile_table(triples, edges, first, second, basis):
    """One actual matching for every local profile, including repeated colors."""
    size = len({triples[e][first] for e in edges})
    other = edges.difference(*basis)
    options = [tuple(subset for k in range(len(group)+1) for subset in combinations(group, k))
               for group in basis]
    table = {}
    trials = 0
    for choice in product(*options):
        trials += 1
        picked = {e for subset in choice for e in subset}
        left = {triples[e][first] for e in picked}
        right = {triples[e][second] for e in picked}
        if len(left) != len(picked) or len(right) != len(picked):
            continue
        free = {e for e in other if triples[e][first] not in left and triples[e][second] not in right}
        rest, _ = projection(triples, free, first, second)
        if rest is None or len(rest) + len(picked) != size:
            continue
        matching = picked | rest
        profile = color_profile(triples, matching, 3-first-second)
        table.setdefault(profile, matching)
        if len(table) == 1 << len(basis):
            break
    if not table:
        raise AssertionError("an allowed matching component has no matching")
    return table, trials


def lift_affine_tables(tables, q):
    """Solve for the all-odd sum. Each table is complete with named lifts."""
    target = (1 << q)-1
    origins, directions = [], []
    variable_count = 0
    equations = [0]*q
    for table in tables:
        origin = next(iter(table))
        basis = bit_rank(p ^ origin for p in table)
        if len(table) != 1 << len(basis):
            return "nonaffine", None
        target ^= origin
        origins.append(origin)
        directions.append(basis)
        for vector in basis:
            support = vector
            while support:
                bit = support & -support
                equations[bit.bit_length()-1] |= 1 << variable_count
                support ^= bit
            variable_count += 1
    bits = linear_solve((row, target >> j & 1) for j, row in enumerate(equations))
    if bits is None:
        return "infeasible", None
    selected = set()
    for table, profile, basis in zip(tables, origins, directions, strict=True):
        for vector in basis:
            if bits & 1:
                profile ^= vector
            bits >>= 1
        selected.update(table[profile])
    return "perfect", selected


def component_matching(q, triples, *, maximum_local_rank=None, acquire=profile_table):
    """Return a decision on any admitted affine projection. Other exits are explicit."""
    if not covered_shores(q, triples):
        return MatchingDecision("infeasible", None, 0, 0, ())
    names, indices = set(range(q)), set(range(len(triples)))
    if maximum_local_rank is None:
        maximum_local_rank = 2*q.bit_length()
    choices = []
    for first, second in combinations(range(3), 2):
        match, allowed = projection(triples, indices, first, second)
        pair = first, second
        if match is None or {triples[e][3-first-second] for e in allowed} != names:
            return MatchingDecision("infeasible", None, 0, 0, pair)
        parts = component_edges(triples, allowed, first, second)
        bases = [parity_basis(triples, part, first, second)[0] for part in parts]
        rank = max(map(len, bases))
        choices.append((rank, first, second, parts, bases))
    trials = 0
    for rank, first, second, parts, bases in sorted(choices, key=lambda x: x[:3]):
        if rank > maximum_local_rank:
            break
        tables = []
        for part, basis in zip(parts, bases, strict=True):
            table, checked = acquire(triples, part, first, second, basis)
            tables.append(table)
            trials += checked
        status, selected = lift_affine_tables(tables, q)
        if status == "nonaffine":
            continue
        if selected is not None and (len(selected) != q or any(
                {triples[e][s] for e in selected} != names for s in range(3))):
            raise AssertionError("a lifted matching failed its original three shores")
        return MatchingDecision(status, selected, rank, trials, (first, second))
    rank, first, second, _, _ = min(choices, key=lambda x: x[:3])
    status = "nonaffine" if all(option[0] <= maximum_local_rank for option in choices) else "rank cap"
    if trials and status == "rank cap":
        status = "nonaffine or over cap"
    return MatchingDecision(status, None, rank, trials, (first, second))
