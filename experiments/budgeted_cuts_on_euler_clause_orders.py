"""Certified expander interleavings and direct boundary sizes after native packet cuts."""

from collections import Counter

import networkx as nx

from check_planar_cold_clause_partition import pair_rows
from noncommuting_signed_boundary_counts import typed_cycle
from regular_sector_spectral_sampler import semidefinite


def certified_visits(graph):
    """Read an Euler tour after an exact certificate that the second eigenvalue is at most 9/2."""
    n = len(graph)
    if (set(graph) != set(range(n)) or n % 2 or graph.is_directed() or nx.number_of_selfloops(graph)
            or not nx.is_connected(graph) or any(d != 6 for _, d in graph.degree())):
        raise ValueError("use a connected loopless six-regular graph on an even number of named triangles")
    certificate = [[9*n*(i == j) - 2*n*graph.number_of_edges(i, j) + 12 for j in range(n)]
                   for i in range(n)]
    if not semidefinite(certificate):
        raise ValueError("the supplied graph exceeds the spectral threshold")
    tour = list(nx.eulerian_circuit(graph, source=0))
    assert len(tour) == 3*n and all(b == tour[(i+1) % len(tour)][0] for i, (_, b) in enumerate(tour))
    return tuple(a for a, _ in tour)


def order_marks(visits):
    seen = Counter()
    order = []
    for triangle in visits:
        order.append(3*triangle + seen[triangle])
        seen[triangle] += 1
    if set(seen) != set(range(len(seen))) or set(seen.values()) != {3}:
        raise ValueError("each named triangle must have exactly three visits")
    return tuple(order)


def triangle_law(order, types, *, frustrated=()):
    """Print six retained rows and three thirteen-row state links per triangle."""
    n = len(types) // 3
    if sorted(order) != list(range(3*n)) or len(types) != 3*n:
        raise ValueError("expected a permutation and one type for each named mark")
    frustrated = frozenset(frustrated)
    if any(j not in range(n) for j in frustrated):
        raise ValueError("a frustrated triangle must be an original triangle")
    marks = [(a, b) for j in range(n) for a, b in
             ((2*j+1, 2*j+2), (2*j+2, 2*j+3), (2*j+3, 2*j+1))]
    core = tuple(row for i, (a, b) in enumerate(marks)
                 for corner in (((0, 0), (1, 1)) if i//3 in frustrated else ((1, 0),))
                 for row in pair_rows(a, b, corner, 2*n+2+i))
    return typed_cycle(core, marks, types, order)


def signed_types(order, grouped_types=False):
    """Attach an alternating or two-run sign sequence to the actual named edges."""
    types = [None]*len(order)
    for i, mark in enumerate(order):
        a = int(i >= len(order)//2) if grouped_types else i % 2
        types[mark] = a, 1-a
    return types


def minimum_word(law, order, types):
    """Use a constant core and minimize each actual shared state with all private helpers one."""
    word = dict.fromkeys(law.core.variables, 0)
    conflicts = 0
    for i, transfer in enumerate(law.transfers):
        left = types[order[i]][0]
        conflicts += left != types[order[i-1]][1]
        word[transfer.packet.left] = left
        word[transfer.packet.helpers[0]] = 1
    return word, conflicts


def windows_after_cuts(size, removed):
    removed = sorted(removed)
    if len(set(removed)) != len(removed) or any(i < 0 or i >= size for i in removed):
        raise ValueError("invalid deleted packet index")
    if not removed:
        return [tuple(range(size))]
    return [tuple(i % size for i in range(a+1, b))
            for a, b in zip(removed, [*removed[1:], removed[0]+size])]


def grouped_cuts(n):
    """Cut just the third mark of the last triangle in each group of at most fourteen."""
    return tuple(3*min(first+14, n)-1 for first in range(0, n, 14))


def boundary_record(visits, windows, shore):
    """Place each entire window on its cheaper side for this fixed set of core blocks."""
    crossing = []
    for sites in windows:
        sides = ([], [])
        for i in sites:
            sides[int(visits[i] in shore)].append(i)
        crossing.extend(min(sides, key=len))
    counts = Counter(visits[i] for i in crossing)
    return len(crossing), sum(min(2, count) for count in counts.values())
