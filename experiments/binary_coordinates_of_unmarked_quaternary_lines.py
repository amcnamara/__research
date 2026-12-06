"""Recover a hidden doubled binary representation from unlabelled two-dimensional subspaces."""

from collections import defaultdict, deque
from dataclasses import dataclass

from binary_column_base_packing import LinearBasis, set_bits
from css_regular_recognition import linear_solve


@dataclass(frozen=True)
class BinarySheets:
    planes: tuple
    columns: tuple
    rays: tuple
    rotation_nullity: int


def distinct_planes(holes):
    planes = tuple(sorted({tuple(sorted(hole)) for hole in holes}))
    if not planes or any(len(p) != 3 or p[0] <= 0 or p[0] ^ p[1] != p[2] for p in planes):
        raise ValueError("expected the three directions of every nonzero edge plane")
    if len({v for p in planes for v in p}) != 3*len(planes):
        raise ValueError("two distinct edge planes meet on a nonzero direction")
    return planes


def rotation_equations(planes):
    """A dependency and its image must vanish for the same choice of local rotations."""
    vectors = [(ray, p[(j+1) % 3]) for p in planes for j, ray in enumerate(p[:2])]
    span = LinearBasis()
    equations = []
    for index, (ray, _) in enumerate(vectors):
        residual, expression = span.reduce(ray)
        if residual:
            span.insert(ray, index)
            continue
        constant = 0
        selectors = defaultdict(int)
        for term in set_bits(expression ^ (1 << index)):
            source, target = vectors[term]
            constant ^= target
            for k in set_bits(source):
                selectors[k] ^= 1 << (term//2)
        for k in set(selectors) | set(set_bits(constant)):
            equations.append((selectors[k], (constant >> k) & 1))
    return equations


def binary_scalings(supports, basis_lines):
    """Solve the row and column scalings of the fundamental matrix in the group of order three."""
    adjacency = defaultdict(list)
    for j, entries in enumerate(supports):
        # A nonzero GF(4) coefficient is 1, omega or omega squared, encoded by 1, 2 or 3.
        for i, coefficient in entries:
            row, column = basis_lines[i], j
            offset = coefficient - 1
            adjacency[column].append((row, offset))
            adjacency[row].append((column, -offset))
    phases = {}
    for start in range(len(supports)):
        if start in phases:
            continue
        phases[start] = 0
        pending = deque([start])
        while pending:
            j = pending.popleft()
            for k, delta in adjacency[j]:
                candidate = (phases[j] + delta) % 3
                if k not in phases:
                    phases[k] = candidate
                    pending.append(k)
                elif phases[k] != candidate:
                    raise ValueError("the quaternary coefficients cannot be scaled into the binary subfield")
    return phases


def coordinates_with_rotations(planes, rotations):
    span = LinearBasis()
    generators = []
    cycles = []
    for j, (a, b, c) in enumerate(planes):
        cycle = (a, c, b) if (rotations >> j) & 1 else (a, b, c)
        cycles.append(cycle)
        n = len(generators)
        if span.insert(a, 2*n):
            if not span.insert(cycle[1], 2*n+1):
                raise ValueError("one quaternary generator spans only a binary half-line")
            generators.append(j)
        elif span.reduce(cycle[1])[0]:
            raise ValueError("the selected binary span is not invariant under the rotation")

    supports = []
    for cycle in cycles:
        residual, expression = span.reduce(cycle[0])
        if residual:
            raise ArithmeticError("the accumulated line generators missed an input")
        occupied = sorted({k//2 for k in set_bits(expression)})
        supports.append([(i, (expression >> (2*i)) & 3) for i in occupied])
    phases = binary_scalings(supports, generators)
    rays = tuple((cycle[phases[j]], cycle[(phases[j]+1) % 3]) for j, cycle in enumerate(cycles))
    columns = []
    for j, entries in enumerate(supports):
        columns.append(sum(1 << i for i, _ in entries))
        actual = [0, 0]
        for i, _ in entries:
            first, second = rays[generators[i]]
            actual[0] ^= first
            actual[1] ^= second
        if tuple(actual) != rays[j]:
            raise ValueError("the recovered binary support does not realize both original directions")
    return tuple(columns), rays


def binary_sheet_coordinates(holes):
    planes = distinct_planes(holes)
    equations = rotation_equations(planes)
    choice = linear_solve(equations)
    if choice is None:
        raise ValueError("no linear order-three map preserves the displayed planes")
    rank = LinearBasis()
    for i, (row, _) in enumerate(equations):
        rank.insert(row, i)
    columns, rays = coordinates_with_rotations(planes, choice)
    return BinarySheets(planes, columns, rays, len(planes)-len(rank.pivots))
