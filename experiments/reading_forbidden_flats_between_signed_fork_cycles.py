"""Recover a shared coordinate basis for the forbidden binary flats of signed fork tables."""

from collections import Counter
from itertools import combinations

from affine_tables_after_signed_fork_cycles import (contracted_fork_tables, extend_fork_assignment,
                                                    lift_fork_bits, received_fork_pair)
from conditional_implication_moments import equations_for
from css_regular_recognition import linear_solve
from forest_phase_characters import basis
from implication_pair_selection import solve_binary
from parity_directions_for_weighted_native_loss import insert, residual
from source_affine_word_search import deficit, greedy_basis


def common_plane_coordinates(planes):
    """Pick two axes of each distinct GF(2) plane forming part of one independent basis."""
    planes = sorted(set(tuple(sorted(plane)) for plane in planes))
    if any(len(p) != 3 or not 0 < p[0] < p[1] or p[0] ^ p[1] != p[2] for p in planes):
        raise ValueError("expected the three nonzero normals of each binary plane")
    incidence = Counter(v for plane in planes for v in plane)
    pairs = {}
    for plane in planes:
        shared = [v for v in plane if incidence[v] > 1]
        if len(shared) > 2:
            raise ValueError("three different intersections would have to be axes of one plane")
        private = [v for v in plane if incidence[v] == 1]
        pairs[plane] = tuple(shared + private[:2-len(shared)])
    axes = sorted({v for pair in pairs.values() for v in pair})
    if len(basis(axes)) != len(axes):
        raise ValueError("the required plane bases exceed the joint dimension")
    return pairs


def affine_hull(atoms):
    anchor = min(atoms)
    hull = {anchor}
    for point in atoms:
        direction = point ^ anchor
        hull.update({v ^ direction for v in hull})
    return hull


def table_equations(scope, atoms):
    words = [tuple(a >> j & 1 for j in range(len(scope))) for a in atoms]
    return equations_for(scope, words)


def maximal_holes(holes):
    """All maximal affine subsets of at most eight forbidden corners."""
    flats = []
    for size in (8, 4, 2, 1):
        for group in combinations(sorted(holes), size):
            subset = frozenset(group)
            if any(subset <= flat for flat in flats):
                continue
            if affine_hull(subset) == subset:
                flats.append(subset)
    return flats


def forbidden_planes(excluded):
    """Eliminate local affine consequences and forced one-normal holes on the common fiber."""
    equations = {}
    events = []
    for scope, tuples in excluded.items():
        holes = {sum(bit << j for j, bit in enumerate(word)) for word in tuples}
        allowed = set(range(1 << len(scope))) - holes
        if not allowed:
            return None
        hull = affine_hull(allowed)
        for row, rhs in table_equations(scope, hull):
            if not insert(row, rhs, equations):
                return None
        for flat in maximal_holes(holes & hull):
            events.append(tuple(table_equations(scope, flat)))

    while True:
        remaining = [r for event in events if (r := residual(event, equations)) is not None]
        if () in remaining:
            return None
        units = [r[0] for r in remaining if len(r) == 1]
        if not units:
            break
        for row, rhs in units:
            if not insert(row, rhs ^ 1, equations):
                return None
    if any(len(r) != 2 for r in remaining):
        raise ValueError("a forbidden flat still has three independent normals")
    return tuple(equations.values()), remaining


def solve_common_planes(equations, events):
    """Translate each forbidden corner to an ordinary binary clause and lift its solution."""
    holes = []
    for (a, left), (b, right) in events:
        holes.append({a: left, b: right, a ^ b: left ^ right})
    # The incidence-weighted basis already maximizes the total number of covered normals.
    axes = sorted(greedy_basis(holes))
    if deficit(holes, axes):
        raise ValueError("the forbidden planes have no shared independent coordinate basis")
    indices = {v: i for i, v in enumerate(axes, 1)}
    clauses = [tuple(-indices[v] if hole[v] else indices[v] for v in sorted(hole) if v in indices)
               for hole in holes]
    true = solve_binary(len(axes), clauses)
    if true is None:
        return None
    lifted = linear_solve([*equations, *((v, i in true) for v, i in indices.items())])
    if lifted is None:
        raise ArithmeticError("the independent axes did not lift through the affine fiber")
    return lifted


def flat_fork_assignment(formula):
    contracted = contracted_fork_tables(formula)
    if contracted is None:
        return None
    names, fixed, excluded = contracted
    flats = forbidden_planes(excluded)
    if flats is None:
        return None
    solution = solve_common_planes(*flats)
    return None if solution is None else lift_fork_bits(formula, names, fixed, solution)


def flat_fork_word(counts):
    return extend_fork_assignment(counts, flat_fork_assignment)


def flat_fork_numbered_pair(printed, repetitions):
    return received_fork_pair(printed, repetitions, flat_fork_word, "calibrated binary flats")
