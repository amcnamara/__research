"""Recover and solve affine tables after contracting binary implications between fork choices."""

from collections import Counter, defaultdict
from itertools import product

from binary_fork_projection_on_numbered_sat import fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from conditional_implication_moments import equations_for
from css_regular_recognition import linear_solve
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from implication_pair_selection import groups
from ordered_connected_words_from_weighted_signed_cuts import VerifiedPair
from reading_signed_sat_multiplicities_with_two_calibrated_banks import numbered_occurrence_comparisons
from separating_mixed_services_on_numbered_sat import numbered_service_pair


def signed_classes(n, clauses):
    """Canonical signed names for the literal SCCs, or None for a forced contradiction."""
    pairs = [(row[0], row[-1]) for row in clauses if 1 <= len(row) <= 2]
    components = groups(n, pairs)
    canonical = {}
    names = {}
    for v in range(1, n+1):
        positive, negative = components[v], components[-v]
        if positive == negative:
            return None
        if positive not in canonical:
            name = len(canonical)//2 + 1
            canonical[positive], canonical[negative] = name, -name
        names[v] = canonical[positive]
    return names


def contracted_fork_tables(formula):
    """Return signed aliases, assigned pure literals and forbidden corners by scope."""
    names = signed_classes(len(formula.variables), formula.clauses)
    if names is None:
        return None
    reduced_rows = []
    for row in formula.clauses:
        reduced = {names[abs(v)] if v > 0 else -names[-v] for v in row}
        if any(-v in reduced for v in reduced):
            continue
        reduced_rows.append(reduced)
    fixed = {}
    while reduced_rows:
        literals = set.union(*reduced_rows)
        pure = {v for v in literals if -v not in literals}
        if not pure:
            break
        fixed.update((abs(v), int(v > 0)) for v in pure)
        reduced_rows = [row for row in reduced_rows if row.isdisjoint(pure)]
    excluded = defaultdict(set)
    for reduced in reduced_rows:
        scope = tuple(sorted(map(abs, reduced)))
        if len(scope) > 3:
            raise ValueError("a remaining fork request has more than three different sites")
        excluded[scope].add(tuple(int(-v in reduced) for v in scope))
    return names, fixed, excluded


def lift_fork_bits(formula, names, fixed, solution):
    bits = {v: fixed.get(abs(label), solution >> abs(label) & 1) ^ (label < 0)
            for v, label in names.items()}
    if any(not any(bits[abs(v)] == (v > 0) for v in row) for row in formula.clauses):
        raise ArithmeticError("the solution failed a signed request after lifting")
    return bits


def affine_fork_assignment(formula):
    """Solve the exact affine quotient. Return None on infeasibility; reject nonaffine tables."""
    reduced = contracted_fork_tables(formula)
    if reduced is None:
        return None
    names, fixed, excluded = reduced
    equations = []
    for scope, holes in excluded.items():
        allowed = set(product((0, 1), repeat=len(scope))) - holes
        if allowed:
            anchor = next(iter(allowed))
            differences = {tuple(x ^ y for x, y in zip(a, anchor, strict=True)) for a in allowed}
            if any(tuple(x ^ y for x, y in zip(a, b, strict=True)) not in differences
                   for a in differences for b in differences):
                raise ValueError("a contracted fork table is nonaffine")
        equations.extend(equations_for(scope, allowed))
    solution = linear_solve(equations)
    if solution is None:
        return None
    return lift_fork_bits(formula, names, fixed, solution)


def extend_fork_assignment(counts, solve):
    source = BinaryLowSource(Counter(counts))
    formula = fork_formula(source)
    bits = solve(formula)
    if bits is None:
        return None
    modes = {h: source.highs[h].maximal[bits[i]] for i, h in enumerate(formula.variables, 1)}
    word = source.match(modes)
    if source.cost(word):
        raise ArithmeticError("the solved fork choices failed an original clause")
    return word


def affine_fork_word(counts):
    return extend_fork_assignment(counts, affine_fork_assignment)


def affine_or_request_word(counts):
    try:
        word = affine_fork_word(counts)
    except ValueError:
        word = None
    return distinct_or_safe_word(counts) if word is None else word


def affine_fork_numbered_pair(printed, repetitions):
    """Acquire the old clauses, solve on their signed names, and score both native words."""
    return received_fork_pair(printed, repetitions, affine_fork_word, "calibrated fork tables")


def received_fork_pair(printed, repetitions, fit, calibrated_method):
    printed = tuple(printed)

    def optional(counts):
        try:
            return fit(counts)
        except ValueError:
            return None

    def choose(counts):
        word = optional(counts)
        return distinct_or_safe_word(counts) if word is None else word

    best = numbered_service_pair(printed, repetitions, choose)
    if max(best.costs) == 0:
        return best
    for chart in numbered_occurrence_comparisons(printed, additional_centers={calibrated_method: optional}):
        if calibrated_method not in chart.readouts:
            continue
        pair = chart.readouts[calibrated_method]
        costs = tuple(cost for _, cost in pair)
        if (max(costs), sum(costs)) < (max(best.costs), sum(best.costs)):
            best = VerifiedPair(calibrated_method, chart.length, None, None, costs,
                                tuple(word for word, _ in pair))
            if max(costs) == 0:
                break
    return best
