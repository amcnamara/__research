"""Recover a named SAT word from ternary phases, including after clause-port permutations."""

from collections import defaultdict
from itertools import product

from binary_subclauses_by_the_signed_types_in_a_received_sat_prism import binary_word_by_type
from complete_folded_prices_from_three_bipartite_horn_matchings import complete_matching_word
from full_support_on_regular_column_directions import echelon
from recovering_the_old_formula_from_signed_prism_conflicts import independent_majority_word, prism_center_word
from two_point_clause_roles_on_the_received_signed_sat_prism import majority_gauge


def ordered_phases(normalized):
    edges = defaultdict(list)
    for row in normalized:
        first, sign = row[0]
        for slot, (v, other_sign) in enumerate(row[1:], 1):
            delta = (other_sign - slot - sign) % 3
            edges[first].append((v, delta))
            edges[v].append((first, -delta))
    phase, components = {}, {}
    consistent = True
    for root in sorted(edges):
        if root in phase:
            continue
        phase[root] = 0
        components[root] = root
        pending = [root]
        while pending:
            v = pending.pop()
            for w, delta in edges[v]:
                value = (phase[v] + delta) % 3
                if w in phase:
                    consistent &= phase[w] == value
                else:
                    phase[w] = value
                    components[w] = root
                    pending.append(w)
    return phase if consistent else None, components


def unordered_phases(normalized, names, roots, record):
    index = {v: i for i, v in enumerate(names)}
    equations = []
    for row in normalized:
        equation = [0] * (len(names) + 1)
        for v, sign in row:
            equation[index[v]] = 1
            equation[-1] += sign
        equations.append(equation)
    # Translation of a whole component leaves every ternary row sum unchanged.
    for root in roots:
        equation = [0] * (len(names) + 1)
        equation[index[root]] = 1
        equations.append(equation)
    reduced, pivots = echelon(equations, len(names), 3)
    pivot_set = set(pivots)
    free = [i for i in range(len(names)) if i not in pivot_set]
    consistent = all(row[-1] == 0 for row in reduced[len(pivots):])
    if record is not None:
        record.update(consistent=consistent, nullity=len(free) + len(roots), free=len(free))
    if not consistent:
        return
    choices = [(0,) * len(free)]
    if 3**len(free) <= max(27, len(normalized)):
        choices = product(range(3), repeat=len(free))
    for values in choices:
        phase = [0] * len(names)
        for j, value in zip(free, values, strict=True):
            phase[j] = value
        for i, pivot in enumerate(pivots):
            row = reduced[i]
            phase[pivot] = (row[-1] - sum(row[j] * phase[j] for j in free)) % 3
        yield dict(zip(names, phase, strict=True))


def three_state_word(rows, *, record=None, try_ordered=True):
    rows = tuple(rows)
    if not rows or any(len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row for row in rows):
        raise ValueError("expected a nonempty proper signed ternary formula")
    gauge = majority_gauge(rows)
    normalized = tuple(tuple((abs(lit), int(lit < 0) ^ gauge[abs(lit)]) for lit in row) for row in rows)
    ordered, components = ordered_phases(normalized)
    roots = sorted(set(components.values()))
    if try_ordered and ordered is not None:
        phases = (ordered,)
        method = "ordered"
    else:
        phases = unordered_phases(normalized, sorted(gauge), roots, record)
        method = "unordered"
    for trial, phase in enumerate(phases, 1):
        levels = {root: {0, 1, 2} for root in roots}
        for row in normalized:
            allowed = levels[components[row[0][0]]]
            allowed.intersection_update(level for level in range(3)
                                        if any((phase[v] == level) ^ s for v, s in row))
            if not allowed:
                break
        else:
            selected = {root: min(values) for root, values in levels.items()}
            word = {v: int(phase[v] == selected[components[v]]) ^ flip for v, flip in gauge.items()}
            assert all(any(word[abs(lit)] ^ (lit < 0) for lit in row) for row in rows)
            if record is not None:
                rainbow = all(len({(phase[v] - s) % 3 for v, s in row}) == 3 for row in normalized)
                record.update(method=method, rainbow=rainbow, trials=trial)
            return word
    return None


def three_state_prism_center(price, record=None):
    def select(rows):
        word = three_state_word(rows, record=record)
        if word is None:
            word = binary_word_by_type(rows)
        return independent_majority_word(rows) if word is None else word
    return prism_center_word(price, record, choose=select)


def numbered_three_state_prism_word(printed):
    return complete_matching_word(printed, three_state_prism_center)
