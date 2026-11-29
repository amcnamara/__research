"""Minimize the number of windable sectors over covers and conditional internal-bit tests."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

from correcting_failed_three_scope_paths import CorrectedPathWinding
from degree_matching_for_three_junction_paths import tied_packet_centers
from paired_winding_at_native_junctions import as_index, windable
from three_junction_winding_on_five_external_bits import (
    JoinedPath, ThreeJunctionSource, paths_by_center_matching, windable_up_to_five,
)
from windable_table_exchange import windable_exchange_steps
from winding_at_signed_five_row_junctions import BITS, COLD


def leaf_costs(centers):
    """Small integer costs that order all products of at most this many factors 1,2,3,4."""
    if centers < 1:
        raise ValueError("a nonempty cover is required")
    lower, upper = F(1), F(2)
    power = 1
    for j in range(1, centers + 1):
        power *= 3
        floor = power.bit_length() - 1
        lower = max(lower, F(floor, j))
        upper = min(upper, F(floor + 1, j))
    numerator = lower.numerator + upper.numerator
    denominator = lower.denominator + upper.denominator
    return {1: 0, 2: denominator, 3: numerator, 4: 2 * denominator}


def adaptive_leaves(path, pins):
    """Optimal named-bit decision leaves. Stop whenever the current exterior table winds."""
    if path.windable():
        return (((), path.table),)

    free = tuple(v for v in path.internal if v not in pins)
    assignments = tuple(product(BITS, repeat=2))
    terms = {}
    for x in path.table:
        word = pins | dict(zip(path.external, x))
        terms[x] = path.terms[as_index(word[v] for v in path.boundary)]

    @cache
    def visit(setting):
        considered = dict(setting)
        branches = [j for j, bits in enumerate(assignments)
                    if all(bits[path.internal.index(v)] == b for v, b in setting)]
        table = {x: sum(weights[j] for j in branches) for x, weights in terms.items()}
        remaining = tuple(v for v in free if v not in considered)
        if not remaining:
            return ((setting, table),)
        if setting:
            # With one internal pin the exterior is the product of a binary and a
            # ternary on disjoint arguments. A fixed row of the binary is scalar.
            left = path.internal[0] in considered or path.internal[0] in pins
            far = path.boundary[2:] if left else path.boundary[:3]
            near_indices = [j for j, v in enumerate(path.external) if v not in far]
            if windable(tuple(w for x,w in table.items() if not any(x[j] for j in near_indices))):
                return ((setting, table),)
        candidates = []
        for v in remaining:
            children = [visit(tuple(sorted((*setting, (v, bit))))) for bit in BITS]
            candidates.append(children[0] + children[1])
        return min(candidates, key=len)

    return visit(())


def hidden_mask(path, pins):
    """Assignment j corresponds to the two-bit expansion of j in path.internal order."""
    return sum(1 << j for j, bits in enumerate(product(BITS, repeat=2))
               if all(v not in pins or pins[v] == bit for v, bit in zip(path.internal, bits)))


def predicate_leaves(path, pins):
    """Find a smallest partition of the feasible hidden words into windable sums."""
    active = hidden_mask(path, pins)
    if path.windable():
        return ((active, path.table),)
    terms = {}
    for x in path.table:
        word = pins | dict(zip(path.external, x))
        terms[x] = path.terms[as_index(word[v] for v in path.boundary)]
    allowed = {}
    for subset in range(1, 16):
        if subset == active or subset & ~active:
            continue
        table = {x: sum(a for j, a in enumerate(weights) if subset & (1 << j))
                 for x, weights in terms.items()}
        # A singleton hidden word separates the three factors into arities 2, 1, 2.
        if subset.bit_count() == 1 or windable_up_to_five(tuple(table.values())):
            allowed[subset] = table

    @cache
    def partition(remaining):
        if not remaining:
            return ()
        first = remaining & -remaining
        return min(((subset,) + partition(remaining ^ subset) for subset in allowed
                    if subset & first and not subset & ~remaining), key=len)
    return tuple((subset, allowed[subset]) for subset in partition(active))


class AdaptivePathWinding(CorrectedPathWinding):
    """Price each local leaf separately at the supplied evidence and optimize their product."""

    def __init__(self, clauses, decorated=False, pins=None, t=COLD, *, centers=None, local_predicates=False):
        ThreeJunctionSource.__init__(self, clauses, decorated, pins, t)
        if centers is None:
            centers = tied_packet_centers(self.groups)
            if centers is None:
                raise ValueError("supply fixed center roles for unrecognized packets")
        centers = frozenset(tuple(sorted(scope)) for scope in centers)
        costs = leaf_costs(len(centers))
        trees = {}

        def score(path):
            tree = (predicate_leaves(path, self.pins) if local_predicates
                    else adaptive_leaves(path, self.pins))
            trees[path.internal] = tree
            return costs[len(tree)]

        chosen = paths_by_center_matching(self.groups, self.incidences, self.signatures, self.pins,
                                          centers, minimum_defects=True, pair_cost=score)
        self.paths = tuple(JoinedPath(pair, self.incidences, self.signatures, self.pins,
                                      require_windable=False) for pair in chosen)
        partitions = tuple(trees[path.internal] for path in self.paths)
        self.trees = None if local_predicates else partitions
        if local_predicates:
            self.hidden_sectors = partitions
        else:
            self.hidden_sectors = tuple(
                tuple((hidden_mask(path, self.pins | dict(setting)), table) for setting, table in tree)
                for path, tree in zip(self.paths, partitions))
        self.failed = []
        self.good_tables = []
        self.factors = []
        for path, tree in zip(self.paths, partitions):
            if len(tree) == 1:
                self.good_tables.append((path.external, path.table))
            else:
                self.failed.append(path)
                self.factors.append(tuple((path.external, table) for _, table in tree))
        self.sectors = prod(len(choices) for choices in self.factors)
        self.exchange_bridge = windable_exchange_steps
        self.prepare_reference()

    def sector_factors(self, label):
        if not 0 <= label < self.sectors:
            raise ValueError("label outside the adaptive sector partition")
        chosen = []
        for choices in self.factors:
            label, digit = divmod(label, len(choices))
            chosen.append(choices[digit])
        return chosen
