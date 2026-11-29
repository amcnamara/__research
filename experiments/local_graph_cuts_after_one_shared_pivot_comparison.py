"""Condition one received comparison, combine independent local cuts, and lift one word."""

from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction

from networkx.utils import UnionFind

from optimizing_whole_star_failures_on_linear_interfaces import StarInterface
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_graphic_whole_star_comparisons_after_parity_pins import (
    GraphWord, PinnedGraph, integer_cut_directions, lift_graph_values, standard_columns,
)
from signed_cut_decoding_when_original_rows_are_graphic import cut_errors, cut_vectors, tree_signs
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def independent_star_parts(columns, owners):
    """Find the finest direct sum after all equations of one star are kept together."""
    standard, _ = standard_columns(columns)
    groups = UnionFind(owners)
    unit_owner = {col: owner for col, owner in zip(standard, owners)
                  if col and col & (col-1) == 0}
    for column, owner in zip(standard, owners):
        while column:
            bit = column & -column
            groups.union(owner, unit_owner[bit])
            column ^= bit
    parts = defaultdict(list)
    for i, owner in enumerate(owners):
        parts[groups[owner]].append(i)
    return tuple(tuple(indices) for indices in parts.values())


def within_rounding_bound(errors, size, lower, tolerance):
    excess = Fraction(errors, size) - Fraction(3, 2048)
    return excess <= 0 or excess**2 <= Fraction(lower, size) + tolerance


def graph_cut_at_unknown_optimum(edges, targets, tolerance=Fraction(1, 1 << 20)):
    """Use attainable integral upper bounds and cut-vector tests to find a rounding scale."""
    if not edges:
        return {}, 0
    start = tree_signs(edges, targets)
    best = len(cut_errors(edges, targets, start))
    orientation = defaultdict(Counter)
    for edge, rhs in zip(edges, targets):
        orientation[tuple(sorted(edge))][rhs] += 1
    low = sum(min(count[0], count[1]) for count in orientation.values())
    if within_rounding_bound(best, len(edges), low, tolerance):
        return start, 0
    high = best
    witness = None
    probes = 0
    while low < high:
        budget = (low + high)//2
        vectors, _ = cut_vectors(edges, targets, start, delta=tolerance,
                                 promise=Fraction(budget, len(edges)))
        probes += 1
        if vectors is None:
            low = budget + 1
        else:
            high = budget
            witness = vectors
    if witness is None:
        witness, _ = cut_vectors(edges, targets, start, delta=tolerance,
                                 promise=Fraction(high, len(edges)))
        probes += 1
    if witness is None:
        raise ArithmeticError("a known integral forest cut failed its Gram feasibility test")
    for candidate in integer_cut_directions(witness, edges, targets):
        errors = len(cut_errors(edges, targets, candidate))
        if within_rounding_bound(errors, len(edges), high, tolerance):
            return candidate, probes
    raise ArithmeticError("finite cut derandomization missed its signed-edge bound")


def local_values(chart, labels, log_size, semidefinite):
    if chart.rank <= log_size or not semidefinite:
        return chart.attained(labels=labels, target=Fraction(9, 160), semidefinite=False,
                              enumerate_rank=log_size)
    active = [i for i, (u, v) in enumerate(chart.edges) if u != v]
    edges = [chart.edges[i] for i in active]
    best = None
    for mask in range(1 << len(chart.pins)):
        targets = chart.chart_targets(mask, labels)
        cut, _ = graph_cut_at_unknown_optimum(edges, [targets[i] for i in active])
        values = chart.evaluations(mask, cut)
        bad = len({owner for owner, a, b in zip(chart.owner, values, labels) if a != b})
        if best is None or bad < best[0]:
            best = bad, mask, values
            if bad == 0:
                break
    return best


@dataclass(frozen=True)
class CombinedWord:
    shared: int
    shared_value: int
    sizes: tuple
    part_costs: tuple
    result: GraphWord


class SharedComparison:
    def __init__(self, rows, *, pin_cap=None, recognizer=None, designation=None):
        self.stars = StarInterface(rows, designation)
        eq = [pair for block in self.stars.reduced for pair in block]
        self.columns = tuple(a for a, _ in eq)
        self.labels = tuple(b for _, b in eq)
        self.owners = tuple(i for i, block in enumerate(self.stars.reduced) for _ in block)
        self.log_size = len(self.stars.rows).bit_length()
        self.pin_cap = self.log_size if pin_cap is None else pin_cap
        self.recognizer = recognizer

    def charts(self, shared):
        lead = 1 << (shared.bit_length()-1) if shared else 0
        shifts = [int(bool(col & lead)) for col in self.columns]
        quotient = [col ^ (shared if tag else 0) for col, tag in zip(self.columns, shifts)]
        parts = []
        for idx in independent_star_parts(quotient, self.owners):
            own = [self.owners[i] for i in idx]
            chart = PinnedGraph([quotient[i] for i in idx], [self.labels[i] for i in idx],
                                own, len(set(own)), self.pin_cap, self.recognizer)
            if chart.edges is None:
                return None
            parts.append((idx, chart))
        return shifts, parts

    def values(self, data, shared, bit, *, semidefinite):
        shifts, parts = data
        joined = [0] * len(self.columns)
        pins = [shared] if shared else []
        pin_values = bit if shared else 0
        costs = []
        for idx, chart in parts:
            right = [self.labels[i] ^ (shifts[i] & bit) for i in idx]
            bad, mask, values = local_values(chart, right, self.log_size, semidefinite)
            costs.append(bad)
            pin_values |= mask << len(pins)
            pins.extend(chart.pins)
            for i, value in zip(idx, values):
                joined[i] = value ^ (shifts[i] & bit)
        return tuple(costs), tuple(pins), pin_values, joined

    def backtrace(self, shared, bit, sizes, attained):
        costs, pins, pin_values, values = attained
        word = lift_graph_values(self.stars, self.owners, self.columns, self.labels,
                                 pins, pin_values, values)
        if sum(costs) != word.bad:
            raise ArithmeticError("component prices disagree with the original stars")
        return CombinedWord(shared, bit, sizes, costs, word)

    def solve(self):
        roots = tuple(dict.fromkeys((0, *self.columns)))
        p = len(self.stars.groups)
        best = None
        best_cost = p + 1
        for allow_round in (False, True):
            for shared in roots:
                data = self.charts(shared)
                if data is None:
                    continue
                sizes = tuple(chart.pivot_count for _, chart in data[1])
                for bit in range(2 if shared else 1):
                    attained = self.values(data, shared, bit, semidefinite=allow_round)
                    cost = sum(attained[0])
                    if cost < best_cost:
                        best_cost = cost
                        best = shared, bit, sizes, attained
                    if 16*cost < p:
                        return self.backtrace(shared, bit, sizes, attained)
        return None if best is None else self.backtrace(*best)


def native_shared_word(printed, **options):
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    answer = SharedComparison(rows, **options).solve()
    if answer is None:
        return None
    result = answer.result
    word = _physical_word(printed, rows, decorated, mapping, result.word, result.cost)
    return replace(answer, result=replace(result, word=word))
