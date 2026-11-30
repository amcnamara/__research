"""Proper five-occurrence SAT sources with planar primals, big grids and branching balls."""

from dataclasses import dataclass
from random import Random

import networkx as nx

from connected_five_clause_folded_sat_fixture import encode_frames, path_frames


@dataclass
class FlagSource:
    graph: nx.Graph
    color: dict
    grid_fibers: tuple
    first_cube: int
    clauses: tuple
    charts: dict


def grid_flags(side):
    """One vertex for each choice of face, incident boundary edge, and its endpoint."""
    if side < 2:
        raise ValueError("the grid needs at least two rows and columns")
    faces = []
    for y in range(side - 1):
        for x in range(side - 1):
            v = y*side + x
            faces.append((v, v+1, v+side+1, v+side))
    boundary = (list(range(side))
                + [y*side + side-1 for y in range(1, side)]
                + [(side-1)*side + x for x in reversed(range(side-1))]
                + [y*side for y in reversed(range(1, side-1))])
    faces.append(tuple(reversed(boundary)))

    graph = nx.Graph()
    fibers = [set() for _ in range(side**2)]
    across = {}
    offset = 0
    for face in faces:
        for j, v in enumerate(face):
            w = face[(j+1) % len(face)]
            a = offset + 2*j
            graph.add_edge(a, a+1)
            graph.add_edge(a+1, offset + 2*((j+1) % len(face)))
            fibers[v].add(a)
            fibers[w].add(a+1)
            opposite = across.pop((w, v), None)
            if opposite is None:
                across[v, w] = a
            else:
                graph.add_edge(a, opposite+1)
                graph.add_edge(a+1, opposite)
        offset += 2*len(face)
    if across:
        raise ArithmeticError("a face edge has no partner")
    return graph, tuple(frozenset(part) for part in fibers)


def grid_and_cubes(side, height, seed=0):
    """Attach a binary tree of cubes to the grid's flag graph by planar edge sums."""
    if height < 0:
        raise ValueError("negative tree height")
    graph, fibers = grid_flags(side)
    color = {v: v % 2 for v in graph}
    first = len(graph)
    for cell in range(2**(height+1) - 1):
        offset = first + 8*cell
        for j in range(8):
            color[offset+j] = j.bit_count() % 2
            for direction in (1, 2, 4):
                if not j & direction:
                    graph.add_edge(offset+j, offset+(j^direction))

        if cell:
            parent = (cell-1)//2
            port = 1 + (cell-1) % 2
            a = first + 8*parent + port
            b = a+4
        else:
            a, b = 0, 1
        if color[a]:
            a, b = b, a
        graph.remove_edge(a, b)
        graph.remove_edge(offset, offset+4)
        graph.add_edge(a, offset+4)
        graph.add_edge(b, offset)

    edges = sorted(tuple(sorted(edge)) for edge in graph.edges)
    names = {edge: i for i, edge in enumerate(edges, 1)}
    rng = Random(seed)
    signs = {i: 1 if rng.getrandbits(1) else -1 for i in names.values()}
    rows, charts = [], {}
    for v in sorted(graph):
        row = tuple(names[tuple(sorted((v, w)))] for w in sorted(graph[v]))
        if len(row) != 3:
            raise ArithmeticError("the host must be cubic at every clause")
        for corner in range(2+color[v]):
            signed = tuple(name*signs[name]*(-1 if corner & (1 << j) else 1)
                           for j, name in enumerate(row))
            rows.append(signed)
            if corner == 0:
                charts[v] = signed
    return FlagSource(graph, color, fibers, first, tuple(rows), charts)


def retained_frames(source, edges, seed, heavy=3, opposed=True):
    """Make genuine two-copy bank rows on the supplied adjacent clause charts."""
    if not edges:
        raise ValueError("a nonempty collection of adjacent charts is required")
    root = next(v for v in edges[0] if source.color[v] == 0)
    shift = source.graph.number_of_edges()
    frozen = tuple((1 if lit > 0 else -1)*(abs(lit)+shift) for lit in source.charts[root])
    proto = []
    for i, edge in enumerate(edges):
        left, right = sorted(edge, key=source.color.__getitem__)
        if not source.graph.has_edge(left, right):
            raise ValueError("a folded link requires an actual common old variable")
        weight = heavy if i % 2 == 0 else 1
        frame, _ = path_frames((source.charts[left], source.charts[right]), frozen, weight, False)[0]
        renamed = [(((left, right)[node], truth, copy), sign)
                   for (node, truth, copy), sign in frame]
        proto.append((renamed, weight))
    if opposed:
        for frame, weight in path_frames((source.charts[root],), frozen, 1, True):
            proto.append(([((root, truth, copy), sign) for (_, truth, copy), sign in frame], weight))
    return encode_frames(proto, seed)


def root_cube_edges(source):
    """Two actual square cycles, their common cube link and one exterior branch."""
    v = source.first_cube
    edges = [(v+j, v+k) for j, k in ((0, 1), (1, 3), (3, 2), (2, 0), (3, 7),
                                      (4, 5), (5, 7), (7, 6), (6, 4))]
    grid = next(w for w in source.graph[v] if w < v)
    return edges + [(v, grid)]
