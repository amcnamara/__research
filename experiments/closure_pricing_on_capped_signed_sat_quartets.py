"""Price capped quartet pieces against a public rational dual by maximum flow."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

import networkx as nx

from fractional_pieces_on_contaminated_numbered_sat_quotients import fit_fractional_quartets
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import bank_counts, complete_literal_word


def piece_value(masses, part):
    return sum(w for scope, w in masses.items() if part.issuperset(scope))


def reduced_value(masses, dual, part):
    return piece_value(masses, part) - sum(dual.get(v, 0) for v in part)


@dataclass
class Price:
    lower: Fraction
    upper: Fraction
    unbranched_multiplier: Fraction
    columns: set
    flows: int


def extremal_closures(masses, dual, slope, forced):
    """Smallest and largest optimal site sets at the same exact multiplier."""
    sites = set(dual)
    scale = lcm(slope.denominator, *(Fraction(w).denominator for w in dual.values()))
    total = sum(masses.values())
    inf = int(scale * (total + sum(dual[v] + slope for v in forced))) + 1
    graph = nx.DiGraph()
    source, sink = ("source",), ("sink",)
    graph.add_nodes_from((source, sink))
    for v in sites:
        graph.add_edge(v, sink, capacity=int(scale * (dual[v] + slope)))
        if v in forced:
            graph.add_edge(source, v, capacity=inf)
    for j, (scope, w) in enumerate(masses.items()):
        row = ("row", j)
        graph.add_edge(source, row, capacity=scale*w)
        graph.add_edges_from(((row, v) for v in scope), capacity=inf)
    residual = nx.algorithms.flow.preflow_push(graph, source, sink)
    free = nx.DiGraph()
    free.add_nodes_from(graph)
    free.add_edges_from((a, b) for a, b, d in residual.edges(data=True) if d["capacity"] > d["flow"])
    low = frozenset(sites.intersection(nx.descendants(free, source)))
    high = frozenset(sites.difference(nx.ancestors(free, sink)))
    net = total - Fraction(residual.graph["flow_value"], scale)
    for part in (low, high):
        if not forced <= part or reduced_value(masses, dual, part) - slope * len(part) != net:
            raise ArithmeticError("closure or flow disagrees with its signed-scope value")
    return low, high, net


def price_piece(masses, dual, limit, *, forced=frozenset(), trim=True):
    """Exact best scalar multiplier on this domain; only returned legal sets count as columns."""
    forced = frozenset(forced)
    if type(limit) is not int or limit < len(forced) or not forced <= dual.keys():
        raise ValueError("invalid forced sites for this cap")
    if any(w <= 0 or type(w) is not int for w in masses.values()):
        raise ValueError("expected positive integer row masses")
    if any(not dual.keys() >= set(s) or len(s) != len(set(s)) or len(s) != 4 for s in masses):
        raise ValueError("expected quartet scopes on the priced sites")
    if any(type(p) not in (int, Fraction) or p < 0 for p in dual.values()):
        raise ValueError("expected nonnegative rational site prices")
    columns = set()
    lower = reduced_value(masses, dual, forced)
    calls = 0

    def keep(part):
        nonlocal lower
        part = set(part)
        if len(part) > limit and not trim:
            return
        while len(part) > limit:
            damage = {v: -dual[v] for v in part - forced}
            for scope, w in masses.items():
                if part.issuperset(scope):
                    for v in scope:
                        if v in damage:
                            damage[v] += w
            drop = min(damage, key=lambda v: (damage[v], v))
            part.remove(drop)
        useful = forced.union(*(set(scope) for scope in masses if part.issuperset(scope)))
        gained = reduced_value(masses, dual, useful)
        lower = max(lower, gained)
        if gained > 0:
            columns.add(useful)

    def flow(slope):
        nonlocal calls
        calls += 1
        low, high, net = extremal_closures(masses, dual, slope, forced)
        keep(low)
        if high != low:
            keep(high)
        return low, high, net

    if limit == len(forced):
        keep(forced)
        return Price(lower, lower, Fraction(sum(masses.values()) + 1), columns, calls)
    low, _, net = flow(Fraction())
    if len(low) <= limit:
        return Price(lower, net, Fraction(), columns, calls)
    large, small = low, forced
    # At slope greater than the total row mass, the forced set is the unique optimum.
    while True:
        slope = Fraction(reduced_value(masses, dual, large) - reduced_value(masses, dual, small),
                         len(large) - len(small))
        low, high, net = flow(slope)
        if len(low) <= limit <= len(high):
            return Price(lower, net + slope*limit, slope, columns, calls)
        if not len(small) < len(low) <= len(high) < len(large):
            raise ArithmeticError("supporting cardinalities did not narrow")
        if len(low) > limit:
            large = low
        else:
            small = high


def component_price(masses, dual, limit, *, omit_one=True):
    """Every legal piece omits a member of any fixed set of K+1 sites."""
    result = price_piece(masses, dual, limit)
    if not omit_one or len(dual) <= limit or result.upper == result.lower:
        return result
    degree = Counter()
    for scope, w in masses.items():
        for v in scope:
            degree[v] += w
    omissions = sorted(dual, key=lambda v: (degree[v]-dual[v], v))[:limit+1]
    upper = None
    for v in omissions:
        remaining = {s: w for s, w in masses.items() if v not in s}
        prices = {u: p for u, p in dual.items() if u != v}
        branch = price_piece(remaining, prices, limit)
        result.columns.update(branch.columns)
        result.lower = max(result.lower, branch.lower)
        result.flows += branch.flows
        upper = branch.upper if upper is None else max(upper, branch.upper)
    result.upper = min(result.upper, upper)
    return result


def price_components(counts, dual, limit, *, omit_one=True):
    """Connected components with no positive reduced part need no additional LP column."""
    masses = {s: sum(w.values()) for s, w in counts.items()}
    graph = nx.Graph()
    for scope in masses:
        graph.add_edges_from((scope[0], v) for v in scope[1:])
    results = []
    for component in nx.connected_components(graph):
        entries = {s: w for s, w in masses.items() if s[0] in component}
        prices = {v: dual.get(v, 0) for v in component}
        results.append(component_price(entries, prices, limit, omit_one=omit_one))
    return results


def cyclic_sites(record):
    """Use the physical exterior names themselves as coordinates."""
    stars = {star.pivot: record.rows[30*j:30*j+30] for j, star in enumerate(record.stars)}
    sites = {abs(v) for row in record.rows for v in row[1:]}
    counts = bank_counts(stars, {v: (v, 0) for v in sites}, all_pairs=False)
    return stars, sites, counts


@dataclass(frozen=True)
class Trial:
    column: frozenset
    preserved: Fraction
    deletion: int
    marked_errors: int
    costs: tuple


@dataclass
class PricedPair:
    words: tuple
    costs: tuple
    trials: list
    proposed: int
    flows: int


def priced_cyclic_pair(printed):
    """Trial individual priced columns until a pair passes the literal numbered verifier."""
    printed = tuple(printed)
    record, decorated = record_from_native(printed)
    stars, sites, counts = cyclic_sites(record)
    pivots = len(stars)
    limit = max(4, 3*(pivots.bit_length()-1))
    mapping = {abs(v): abs(v) for clause in printed for v in clause}
    masses = {s: w.total() for s, w in counts.items()}

    def complete(fit):
        pairs = []
        for flip in (0, 1):
            exterior = {v: fit.word.get(v, 0) ^ flip for v in sites}
            pairs.append(complete_literal_word(printed, record.rows, decorated, mapping, stars, exterior))
        return tuple(word for word, _ in pairs), tuple(loss for _, loss in pairs)

    fit, base, _ = fit_fractional_quartets(counts, limit)
    words, costs = complete(fit)
    initial = Trial(frozenset(), base.preserved, fit.cut_weight, fit.measured_loss, costs)
    result = PricedPair(words, costs, [initial], 0, 0)
    if 16*max(costs) < 45*pivots:
        return result
    prices = price_components(counts, base.dual, limit, omit_one=False)
    columns = set().union(*(p.columns for p in prices))
    result.proposed = len(columns)
    result.flows = sum(p.flows for p in prices)
    ordered = sorted(columns, key=lambda s: (-reduced_value(masses, base.dual, s), len(s), tuple(sorted(s))))
    for part in ordered:
        fit, packing, _ = fit_fractional_quartets(counts, limit, extra_pieces=(part,))
        words, costs = complete(fit)
        result.trials.append(Trial(part, packing.preserved, fit.cut_weight, fit.measured_loss, costs))
        if (max(costs), sum(costs)) < (max(result.costs), sum(result.costs)):
            result.words, result.costs = words, costs
        if 16*max(costs) < 45*pivots:
            break
    return result
