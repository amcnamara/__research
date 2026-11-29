"""Collective binary-current updates and tolerant solvers on named star equations."""

from collections import Counter, defaultdict

from canceling_unobserved_star_components_in_activity_polynomials import (
    ActivityComponents, fundamental, indices,
)
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from grouped_tree_selection import insert
from synthesizing_pauli_clause_updates import binary_system, parity


def shortened_basis(rows, selected):
    """Return an independent kernel basis in the original row coordinates."""
    sites = tuple(indices(selected))
    _, local = fundamental([rows[i] for i in sites])
    return [sum(1 << sites[i] for i in indices(circuit)) for circuit in local]


def collective_step(rows, current, activity, rng):
    if activity <= 0 or activity >= 1:
        raise ValueError("the rational activity must be strictly between zero and one")
    if current < 0 or current >> len(rows) or row_sum(rows, current):
        raise ValueError("the starting word must be a closed current")
    selected = current
    for i in range(len(rows)):
        if not (current >> i) & 1 and rng.randrange(activity.denominator) < activity.numerator:
            selected |= 1 << i
    basis = shortened_basis(rows, selected)
    return selected, row_sum(basis, rng.getrandbits(len(basis)))


def selected_solution(rows, target, selected, variables):
    return binary_system([(rows[i], (target >> i) & 1) for i in indices(selected)], variables)[0]


def near_square_sample(rows, variables, rng, degree_cap=128):
    size = (26*variables + 24)//25
    if size > len(rows):
        raise ValueError("the input has fewer rows than the required sample size")
    draw = rng.sample(range(len(rows)), size)
    counts = Counter(v for i in draw for v in indices(rows[i]))
    hot = sum(1 << v for v, count in counts.items() if count > degree_cap)
    return draw, [i for i in draw if not rows[i] & hot]


def tolerant_component_word(rows, target, variables, rank_cap=2):
    """Minimize signed losses when each distinct-scope component fits the rank cap."""
    counts = defaultdict(lambda: [0, 0])
    for i, mask in enumerate(rows):
        counts[mask][(target >> i) & 1] += 1
    labels = list(counts)
    components = ActivityComponents(labels).component
    equations = []
    minimum = 0
    for i in range(len(labels)):
        members = components[i]
        if i != members[0]:
            continue
        local = [labels[j] for j in members]
        involved = 0
        for mask in local:
            involved |= mask
        pivots, columns = {}, []
        for v in indices(involved):
            column = sum(((mask >> v) & 1) << j for j, mask in enumerate(local))
            if insert(pivots, column):
                columns.append(column)
            if len(columns) > rank_cap:
                return None
        best = None
        for choice in range(1 << len(columns)):
            output = row_sum(columns, choice)
            loss = sum(counts[mask][1 ^ ((output >> j) & 1)] for j, mask in enumerate(local))
            if best is None or loss < best[0]:
                best = loss, output
        loss, output = best
        minimum += loss
        equations.extend((mask, (output >> j) & 1) for j, mask in enumerate(local))
    word, _ = binary_system(equations, variables)
    if word is None or sum(parity(mask & word) != ((target >> i) & 1)
                           for i, mask in enumerate(rows)) != minimum:
        raise ArithmeticError("the optimal component outputs did not glue")
    return minimum, word


def native_opposite_word(checks):
    """Use conserved exterior pairings in each equal-scope class as signed equations."""
    clauses = defaultdict(list)
    for p, a, b in checks.model.rows:
        clauses[abs(p)].append((a, b))
    groups = defaultdict(list)
    for p, slots in checks.slots.items():
        groups[frozenset(map(abs, slots))].append(p)
    position = {v: i for i, v in enumerate(checks.sites)}
    equations = []
    for pivots in groups.values():
        partners = defaultdict(set)
        for p in pivots:
            for a, b in clauses[p]:
                partners[abs(a)].add(abs(b))
                partners[abs(b)].add(abs(a))
        for p in pivots:
            for a, b in clauses[p]:
                if len(partners[abs(a)]) == len(partners[abs(b)]) == 1:
                    mask = (1 << position[abs(a)]) ^ (1 << position[abs(b)])
                    equations.append((mask, 1 ^ (a < 0) ^ (b < 0)))
    fill, _ = binary_system(equations, len(position))
    if fill is None:
        return None
    return checks.round_word(dict.fromkeys(position, 0),
                             fill={v: (fill >> i) & 1 for v, i in position.items()})
