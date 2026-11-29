"""Recognize a graph on conditioned comparisons and lift a near-consistent cut."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from css_regular_recognition import linear_solve
from decoding_exterior_differences_from_three_shared_sites import best_orientation
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from mixed_nae_rounding_at_the_original_clause_cutoff import GaussianQuantiles
from optimizing_whole_star_failures_on_linear_interfaces import StarInterface, count_bad
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_decoding_when_original_rows_are_graphic import (
    conditional_cut_word, cut_vectors, tree_signs,
)
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def fano_point(columns):
    """Find a point of a seven-element binary plane restriction, if present."""
    points = set(columns) - {0}
    for a in sorted(points):
        pairs = [b for b in points if b < (a ^ b) and (a ^ b) in points]
        for b, c in combinations(pairs, 2):
            if (b ^ c) in points and (a ^ b ^ c) in points:
                return a
    return None


def remove_fano_planes(columns, cap):
    reduced = list(columns)
    tags = [0] * len(reduced)
    pins = []
    while (point := fano_point(reduced)) is not None:
        if len(pins) == cap:
            return None
        lead = 1 << (point.bit_length()-1)
        tag = 1 << len(pins)
        for i, col in enumerate(reduced):
            if col & lead:
                reduced[i] ^= point
                tags[i] |= tag
        pins.append(point)
    return reduced, tags, pins


def standard_columns(columns):
    """Give input columns in a basis of actual independent columns."""
    echelon = {}
    result = []
    for col in columns:
        tag = 0
        while col:
            pivot = col.bit_length()-1
            if pivot not in echelon:
                unit = 1 << len(echelon)
                echelon[pivot] = col, tag ^ unit
                tag = unit
                break
            row, change = echelon[pivot]
            col ^= row
            tag ^= change
        result.append(tag)
    return result, len(echelon)


@dataclass(frozen=True)
class GraphWord:
    pins: tuple
    chart: int
    bad: int
    cost: int
    word: dict


def integer_cut_directions(vectors, edges, targets):
    n = len(vectors)
    for j in range(n):
        yield {v: int(row[j] < 0) for v, row in vectors.items()}
    grid = GaussianQuantiles(32768 * n)
    yield conditional_cut_word(vectors, edges, targets,
                               (grid.quantile(i) for i in range(grid.mesh)))


def rounded_cuts(edges, targets, start, promise, tolerance):
    vectors, _ = cut_vectors(edges, targets, start, delta=tolerance, promise=promise)
    if vectors is not None:
        yield from integer_cut_directions(vectors, edges, targets)


def lift_graph_values(stars, owner, columns, labels, pins, chart, values):
    """Keep all recovered rows and the pin values while restoring original bridge requests."""
    dirty = {i for i, lhs, rhs in zip(owner, values, labels) if lhs != rhs}
    equations = list(zip(columns, values))
    equations.extend((pin, (chart >> i) & 1) for i, pin in enumerate(pins))
    for i, block in enumerate(stars.original):
        if i not in dirty:
            equations.extend(block)
    raw = linear_solve(equations)
    if raw is None or count_bad(stars.original, raw) != len(dirty):
        raise ArithmeticError("chart, graph cut and original comparison blocks disagree")
    outside = {v: (raw >> i) & 1 for i, v in enumerate(stars.names)}
    word, cost = best_orientation(stars.rows, outside)
    if 2*cost > 5*len(stars.groups) + 10*len(dirty):
        raise ArithmeticError("native star score exceeds the two-orientation bound")
    return GraphWord(pins, chart, len(dirty), cost, word)


class PinnedGraph:
    def __init__(self, columns, labels, owner, pivot_count, cap, recognizer=None):
        self.columns, self.labels, self.owner = columns, labels, owner
        self.pivot_count = pivot_count
        projection = remove_fano_planes(columns, cap)
        self.edges = None
        self.pins = ()
        if projection is not None:
            reduced, self.tags, pins = projection
            self.pins = tuple(pins)
            self.standard, self.rank = standard_columns(reduced)
            self.edges = graphic_edges(self.standard, self.rank, recognizer)

    def chart_targets(self, chart, labels=None):
        labels = self.labels if labels is None else labels
        return [rhs ^ ((chart & tag).bit_count() % 2) for rhs, tag in zip(labels, self.tags)]

    def evaluations(self, chart, cut):
        return [((chart & tag).bit_count() % 2) ^ (cut[u] ^ cut[v] if u != v else 0)
                for (u, v), tag in zip(self.edges, self.tags)]

    def attained(self, *, target=Fraction(1, 16), semidefinite=True, enumerate_rank=-1, labels=None):
        """Try fast forest cuts on every chart before the finite deterministic SDP rounding."""
        if self.edges is None:
            return None
        labels = self.labels if labels is None else labels
        pivots = self.pivot_count
        if self.rank <= enumerate_rank:
            best = None
            for chart in range(1 << len(self.pins)):
                shifts = [(chart & tag).bit_count() % 2 for tag in self.tags]
                for x in range(1 << self.rank):
                    values = [shift ^ ((x & col).bit_count() % 2)
                              for shift, col in zip(shifts, self.standard)]
                    bad = len({i for i, value, rhs in zip(self.owner, values, labels) if value != rhs})
                    if best is None or bad < best[0]:
                        best = bad, chart, values
                    if bad == 0:
                        return best
            return best
        active = [i for i, (u, v) in enumerate(self.edges) if u != v]
        graph = [self.edges[i] for i in active]
        best = None
        tolerance = Fraction(1, 1 << 20)
        for use_sdp in ((False, True) if semidefinite else (False,)):
            for chart in range(1 << len(self.pins)):
                targets = self.chart_targets(chart, labels)
                right = [targets[i] for i in active]
                bits = tree_signs(graph, right)
                cuts = (bits,)
                if use_sdp:
                    permanent = {owner for owner, (u, v), target in zip(self.owner, self.edges, targets)
                                 if u == v and target}
                    if not graph or len(permanent) >= target*pivots:
                        continue
                    promise = min(1, 19*pivots*tolerance / len(graph))
                    cuts = rounded_cuts(graph, right, bits, promise, tolerance)
                for cut in cuts:
                    values = self.evaluations(chart, cut)
                    bad = len({i for i, b, t in zip(self.owner, values, labels) if b != t})
                    if best is None or bad < best[0]:
                        best = bad, chart, values
                    if bad < target*pivots:
                        return bad, chart, values
        return best


class GraphicStars(PinnedGraph):
    def __init__(self, rows, *, recognizer=None, pin_cap=None, designation=None):
        self.stars = StarInterface(rows, designation)
        owner = [i for i, block in enumerate(self.stars.reduced) for _ in block]
        equations = [eq for block in self.stars.reduced for eq in block]
        cap = len(self.stars.rows).bit_length() if pin_cap is None else pin_cap
        super().__init__([a for a, _ in equations], [b for _, b in equations], owner,
                         len(self.stars.groups), cap, recognizer)

    def lift(self, chart, values):
        return lift_graph_values(self.stars, self.owner, self.columns, self.labels,
                                 self.pins, chart, values)

    def solve(self):
        attained = self.attained()
        return None if attained is None else self.lift(attained[1], attained[2])


def native_graph_word(printed, **options):
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    result = GraphicStars(rows, **options).solve()
    if result is None:
        return None
    physical = _physical_word(printed, rows, decorated, mapping, result.word, result.cost)
    return GraphWord(result.pins, result.chart, result.bad, result.cost, physical)
