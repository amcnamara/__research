"""A complete native compiler with short readable port words and half-row transport."""

from math import isqrt

from entropy_of_quadratic_encoders_on_energy_shells import binary_rank
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, colored_links
from sampler_local_views import mgg_edges
from short_port_words_on_the_robust_reference import nine_port_links
from stable_signed_colors_on_robust_reprints import reference_translate, translated_links


TWELVE = (0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13)


def euler_circuits(vertices, ends, indices):
    incident = [[] for _ in range(vertices)]
    for edge in indices:
        a, b = ends[edge]
        incident[a].append(edge)
        incident[b].append(edge)
    used = bytearray(len(ends))
    for start, remaining in enumerate(incident):
        if not remaining:
            continue
        stack = [(start, -1)]
        circuit = []
        while stack:
            u, entered = stack[-1]
            while incident[u] and used[incident[u][-1]]:
                incident[u].pop()
            if incident[u]:
                edge = incident[u].pop()
                a, b = ends[edge]
                used[edge] = 1
                stack.append((b if u == a else a, edge))
            else:
                stack.pop()
                if entered != -1:
                    circuit.append(entered)
        if circuit:
            yield circuit


def factor_colors(vertices, edges):
    """Four degree-two factors of an eight-regular completion give twelve colors."""
    count = len(edges)
    ends = list(edges)
    ends.extend((a+vertices, b+vertices) for a, b in edges)
    degree = [0]*vertices
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
    if any(d > 8 for d in degree):
        raise ValueError("orbit quotient degree exceeds eight")
    for v, d in enumerate(degree):
        ends.extend([(v, v+vertices)]*(8-d))
    factors = [range(len(ends))]
    for _ in range(2):
        following = []
        for factor in factors:
            even, odd = [], []
            for circuit in euler_circuits(2*vertices, ends, factor):
                if len(circuit) % 2:
                    raise ValueError("an even-sized Euler circuit was required for the split")
                even.extend(circuit[::2])
                odd.extend(circuit[1::2])
            following.extend((even, odd))
        factors = following
    colors = [None]*count
    for j, factor in enumerate(factors):
        for cycle in euler_circuits(2*vertices, ends, factor):
            for i, edge in enumerate(cycle):
                if edge < count:
                    c = 2 if len(cycle) % 2 and i == len(cycle)-1 else i % 2
                    colors[edge] = TWELVE[3*j+c]
    return colors


def half_orbits(side):
    if side < 2 or side % 2:
        raise ValueError("a half-row translation requires even side")
    pairs = {tuple(sorted((a, b))) for a, b in mgg_edges(side)}
    lifts, endpoints = [], []
    vertices = side*side//2
    half = side//2
    for a, b in sorted(pairs):
        other = tuple(sorted((reference_translate(a, side), reference_translate(b, side))))
        if (a, b) > other:
            continue
        if other not in pairs:
            raise ValueError("the simple edge set fails half-row invariance")
        x, y = divmod(a, side)
        i = x*half+y%half
        x, y = divmod(b, side)
        j = x*half+y%half
        if i == j:
            j = vertices
            vertices += 1
        endpoints.append((i, j))
        lifts.append(((a, b),) if (a, b) == other else ((a, b), other))
    return vertices, endpoints, lifts


def invariant_readable_links(side):
    vertices, edges, lifts = half_orbits(side)
    for color, orbit in zip(factor_colors(vertices, edges), lifts, strict=True):
        for a, b in orbit:
            yield a, b, color


def nonreference_links(side):
    return translated_links(side) if side % 2 == 0 else colored_links(side)


def compile_formula(clauses):
    clauses = tuple(tuple(row) for row in clauses)
    occupied = sum(6+2*sum(literal > 0 for literal in row) for row in clauses)
    side = isqrt(occupied)
    symmetric = side >= 10 and side % 2 == 0 and side*side == occupied
    scope = {abs(x) for row in clauses for x in row}
    return RobustMatchingLift(clauses, 13, reference_links=invariant_readable_links if symmetric else nine_port_links,
                              wire_routings={w:nonreference_links for w in scope})


def consistent_clause_parities(clauses):
    """The total old decision used for the counting lower bound."""
    clauses = tuple(tuple(c) for c in clauses)
    if any(len(c) != 3 or any(type(x) is not int or x == 0 for x in c)
           or len({abs(x) for x in c}) != 3 for c in clauses):
        return False
    names = {v:i for i, v in enumerate(sorted({abs(x) for c in clauses for x in c}))}
    rows = [sum(1 << names[abs(x)] for x in c) for c in clauses]
    charges = [sum(x > 0 for x in c) % 2 for c in clauses]
    return binary_rank(rows) == binary_rank((row << 1) | c for row, c in zip(rows, charges))
