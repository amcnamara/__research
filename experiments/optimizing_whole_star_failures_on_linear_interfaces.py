"""Find a minimum number of failed affine blocks and lift the exterior to a native word."""

from collections import Counter
from dataclasses import dataclass

import networkx as nx

from css_regular_recognition import linear_solve
from decoding_exterior_differences_from_three_shared_sites import best_orientation
from exterior_pair_waves_before_pivot_repair import role_rows
from readout_frontier import basis_insert
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def tagged_insert(basis, vector, tag):
    """Return the residual tag on a dependence, or zero on an insertion."""
    while vector:
        column = vector.bit_length() - 1
        if column not in basis:
            basis[column] = vector, tag
            return 0
        old, carry = basis[column]
        vector ^= old
        tag ^= carry
    return tag


def ranks_and_suffix(blocks):
    prefix = {}
    ranks = [0]
    for block in blocks:
        for row, _ in block:
            basis_insert(prefix, row)
        ranks.append(len(prefix))
    suffix = {}
    birth = {}
    widths = [0] * (len(blocks) + 1)
    for i in reversed(range(len(blocks))):
        for row, _ in blocks[i]:
            while row:
                column = row.bit_length() - 1
                if column not in suffix:
                    suffix[column] = row
                    birth[column] = i
                    break
                row ^= suffix[column]
        widths[i] = ranks[i] + len(suffix) - ranks[-1]
    return tuple(widths), suffix, birth


def next_interface(previous, block, suffix, birth, cut):
    """Intersect the live prefix plus the new block with the remaining suffix."""
    quotient = {}
    intersection = {}
    for row in (*previous, *(a for a, _ in block)):
        remainder = 0
        vector = row
        while vector:
            column = vector.bit_length() - 1
            if birth.get(column, -1) >= cut:
                vector ^= suffix[column]
            else:
                bit = 1 << column
                remainder |= bit
                vector ^= bit
        direction = tagged_insert(quotient, remainder, row)
        basis_insert(intersection, direction)
    return tuple(intersection.values())


def subset_xors(columns):
    values = [0]
    for column in columns:
        values.extend([value ^ column for value in values])
    return values


def signatures(left, right, equations):
    """Compatible endpoint evaluations have equal left/right signatures."""
    dimension = len(left) + len(right)
    basis = {}
    constraints = {}
    for i, row in enumerate((*left, *right)):
        basis_insert(constraints, tagged_insert(basis, row, 1 << i))
    for row, rhs in equations:
        basis_insert(constraints, tagged_insert(basis, row, rhs << dimension))
    columns = [0] * (dimension + 1)
    for i, constraint in enumerate(constraints.values()):
        while constraint:
            bit = constraint & -constraint
            columns[bit.bit_length() - 1] |= 1 << i
            constraint ^= bit
    old = subset_xors(columns[:len(left)])
    new = subset_xors(columns[len(left):dimension])
    return old, [signature ^ columns[-1] for signature in new]


@dataclass(frozen=True)
class BlockMinimum:
    widths: tuple
    bad: int | None = None
    clean: tuple | None = None
    exterior: int | None = None


def minimum_bad_blocks(blocks, width_cap=None, *, weights=None):
    """Minimize the total positive weight of blocks containing a violated equation."""
    blocks = tuple(tuple(block) for block in blocks)
    if any(type(row) is not int or row < 0 or rhs not in (0, 1)
           for block in blocks for row, rhs in block):
        raise ValueError("expected nonnegative binary masks and Boolean right sides")
    weights = (1,)*len(blocks) if weights is None else tuple(weights)
    if len(weights) != len(blocks) or any(type(w) is not int or w <= 0 for w in weights):
        raise ValueError("expected one positive integer weight per block")
    infinity = sum(weights) + 1
    widths, suffix, birth = ranks_and_suffix(blocks)
    if width_cap is not None and max(widths) > width_cap:
        return BlockMinimum(widths)
    previous = ()
    distances = [0]
    history = []
    for i, block in enumerate(blocks):
        current = next_interface(previous, block, suffix, birth, i + 1)
        if len(current) != widths[i + 1]:
            raise ArithmeticError("intersection and rank profile disagree")
        costs = [infinity] * (1 << len(current))
        parents = [None] * len(costs)
        for enforce, equations in ((True, block), (False, ())):
            old, new = signatures(previous, current, equations)
            best = {}
            for state, signature in enumerate(old):
                choice = (distances[state] + (0 if enforce else weights[i]), state)
                if signature not in best or choice < best[signature]:
                    best[signature] = choice
            for state, signature in enumerate(new):
                if signature in best:
                    cost, parent = best[signature]
                    if cost < costs[state]:
                        costs[state] = cost
                        parents[state] = (parent, enforce)
        if any(parent is None for parent in parents):
            raise ArithmeticError("a free transition must reach every interface evaluation")
        history.append(parents)
        distances, previous = costs, current
    state = 0
    clean = []
    for parents in reversed(history):
        state, enforce = parents[state]
        clean.append(enforce)
    clean.reverse()
    word = linear_solve(eq for block, keep in zip(blocks, clean) if keep for eq in block)
    if word is None or count_bad(blocks, word, weights=weights) != distances[0]:
        raise ArithmeticError("affine backtrace failed its exact block score")
    return BlockMinimum(widths, distances[0], tuple(clean), word)


def count_bad(blocks, word, *, weights=None):
    violations = (any((word & a).bit_count() % 2 != rhs for a, rhs in block)
                  for block in blocks)
    if weights is None:
        return sum(violations)
    return sum(w for w, failed in zip(weights, violations, strict=True) if failed)


def marked_path(group):
    sides = [[row for row in group if (row[0] < 0) == sign][:10] for sign in (0, 1)]
    return tuple(row for pair in zip(*sides) for row in pair)


class StarInterface:
    def __init__(self, rows, designation=None):
        self.groups = role_rows(rows, designation)
        self.rows = tuple(row for group in self.groups.values() for row in group)
        self.names = sorted({abs(v) for _, a, b in self.rows for v in (a, b)})
        index = {v: i for i, v in enumerate(self.names)}
        paths = [marked_path(group) for group in self.groups.values()]
        def endpoints(row):
            return tuple(sorted(map(abs, row[1:])))
        counts = Counter(endpoints(row) for path in paths for row in path)
        graph = nx.Graph()
        graph.add_edges_from(counts)
        self.bridges = {tuple(sorted(edge)) for edge in nx.bridges(graph)
                        if counts[tuple(sorted(edge))] == 1}
        def comparisons(path):
            requests = [((1 << index[abs(a)]) ^ (1 << index[abs(b)]),
                         ((p < 0) + (a < 0) + (b < 0)) % 2) for p, a, b in path]
            return tuple((left ^ right, s ^ t)
                         for (left, s), (right, t) in zip(requests, requests[1:]))
        self.original = tuple(comparisons(path) for path in paths)
        self.reduced = tuple(comparisons([row for row in path if endpoints(row) not in self.bridges])
                             for path in paths)

    def solve(self, width_cap=None):
        """Return the measured profile and a scored word on the logarithmic-width branch."""
        if width_cap is None:
            width_cap = len(self.rows).bit_length()
        result = minimum_bad_blocks(self.reduced, width_cap)
        if result.bad is None:
            return result, None, None
        raw = linear_solve(eq for block, keep in zip(self.original, result.clean)
                           if keep for eq in block)
        if raw is None or count_bad(self.original, raw) != result.bad:
            raise ArithmeticError("marked bridge extension failed")
        exterior = {v: (raw >> i) & 1 for i, v in enumerate(self.names)}
        word, cost = best_orientation(self.rows, exterior)
        if 2 * cost > 5 * len(self.groups) + 10 * result.bad:
            raise ArithmeticError("two-orientation literal guarantee failed")
        return BlockMinimum(result.widths, result.bad, result.clean, raw), word, cost


def native_interface_word(printed, width_cap=None, *, designation=None):
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    result, word, cost = StarInterface(rows, designation).solve(width_cap)
    if word is None:
        return result, None, None
    return result, _physical_word(printed, rows, decorated, mapping, word, cost), cost
