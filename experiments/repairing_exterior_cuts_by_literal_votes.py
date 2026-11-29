"""Select exterior flips using the actual literal orientations at a certified cut."""

from collections import Counter
from fractions import Fraction

from global_exterior_cuts_on_balanced_pivot_rows import certified_cut
from joint_pivot_bias_and_exterior_gram import opposition
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def literal_vote_word(rows, center, tolerance=Fraction(1, 100)):
    """Rows have their pivot first. Count true literals on center-mixed exterior pairs."""
    degree = Counter()
    objections = Counter()
    for _, left, right in rows:
        degree.update((abs(left), abs(right)))
        left_true = center[abs(left)] ^ (left < 0)
        right_true = center[abs(right)] ^ (right < 0)
        if left_true != right_true:
            objections[abs(left if left_true else right)] += 1
    cut = {v: bit ^ (objections[v] * tolerance.denominator <= degree[v] * tolerance.numerator)
           for v, bit in center.items()}
    word = optimal_word(rows, cut)
    return loss(rows, word), word


def repair_from_clauses(rows, pivots=None, tolerance=Fraction(1, 100)):
    """Try both orientations of the recovered center and rescore the cheaper complete word."""
    rows = tuple(rows)
    if pivots is None:
        frequency = Counter(abs(lit) for row in rows for lit in row)
        pivots = {v for v, count in frequency.items() if count == 30}
    ordered = []
    weights = Counter()
    sites = set()
    for row in rows:
        pivot = [lit for lit in row if abs(lit) in pivots]
        if len(pivot) != 1:
            return None
        left, right = (lit for lit in row if abs(lit) not in pivots)
        ordered.append((pivot[0], left, right))
        sites.update((abs(left), abs(right)))
        weights[tuple(sorted((abs(left), abs(right))))] += 1 - 2*opposition(left, right)
    decision = certified_cut(sorted(sites), weights)
    if decision is None:
        return None
    center = decision[0]
    other = {v: bit ^ 1 for v, bit in center.items()}
    return min((literal_vote_word(ordered, c, tolerance) for c in (center, other)),
               key=lambda candidate: candidate[0])


def repair_received(printed, designated_names=None):
    source, decorated, mapping = recover_printed_junctions(printed)
    pivots = None if designated_names is None else {v for v, label in mapping.items()
                                                   if abs(label) in designated_names}
    result = repair_from_clauses(source, pivots)
    if result is None:
        return None
    cost, word = result
    return cost, _physical_word(printed, source, decorated, mapping, word, cost)
