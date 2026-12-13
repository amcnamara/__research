"""A single parity across t independent ladder choices in one connected planar matching graph."""

from collections import Counter
from fractions import Fraction
from itertools import pairwise
from types import SimpleNamespace

import networkx as nx

from branching_syndrome_tables_on_the_measured_sat_prism import Boundaries, acquired_coordinates
from check_recovered_prism_matchings_with_a_third_port_use import packet, rejected, typed
from planar_matchings_with_parities_on_reused_prism_ports import PlaneShore, edge
from random_column_bases_on_affine_sat import columns_of
from shore_syndrome_intersections_on_numbered_sat_prisms import ShoreAlphabet, block_profile, kernel_order
from signed_prism_ports_as_general_perfect_matchings import GeneralShore


def skeleton(k):
    """Truncate each grid vertex to a square and pair outward ports along the perimeter."""
    def vertex(i, j, d):
        return 4*(i*k+j) + d

    g = nx.Graph()
    rings = {}
    for i in range(k):
        for j in range(k):
            ring = [vertex(i, j, d) for d in range(4)]
            rings[i, j] = ring
            nx.add_cycle(g, ring)
            if i:
                g.add_edge(ring[0], vertex(i-1, j, 2))
            if j:
                g.add_edge(ring[3], vertex(i, j-1, 1))
    for j in range(0, k, 2):
        for side, d in [(0, 0), (k-1, 2)]:
            g.add_edge(vertex(side, j, d), vertex(side, j+1, d))
            g.add_edge(vertex(j, side, 3-d), vertex(j+1, side, 3-d))
    assert all(g.degree[v] == 3 for v in g) and nx.check_planarity(g)[0]
    return g, rings


def copies(k, r):
    """Splice the k cut rungs into triangles replacing the first row of cells."""
    assert k >= 2 and k % 2 == 0 and r >= 6 and r % 4 == 2
    g, rings = skeleton(k)
    orig = g.copy()
    graph = nx.Graph()
    links = {}
    chosen = set()
    for v in sorted(g):
        group = [2*r*k + 3*v + d for d in range(3)]
        nx.add_cycle(graph, group)
        for w, h in zip(sorted(g[v]), group, strict=True):
            links[v, w] = h
    for j in range(k):
        ring = rings[0, j]
        g.remove_edge(ring[0], ring[1])
        for d, v in enumerate(ring):
            chosen.add(edge(links[v, ring[d-1]], links[v, ring[(d+1)%4]]))
        ladder = nx.circular_ladder_graph(r)
        ladder.remove_edge(2, 2+r)
        start = 2*r*j
        graph.add_edges_from((start+v, start+w) for v, w in ladder.edges)
        graph.add_edge(start+2, links[ring[0], ring[1]])
        graph.add_edge(start+2+r, links[ring[1], ring[0]])
        chosen.update((start+i, start+i+1) for i in range(0, 2*r, 2))
    assert nx.is_connected(g)
    for v, w in g.edges():
        link = edge(links[v, w], links[w, v])
        graph.add_edge(*link)
        if not (v//4 == w//4 and v//4 < k):
            chosen.add(link)
    assert nx.is_perfect_matching(graph, chosen)
    assert nx.is_connected(graph) and nx.check_planarity(graph)[0]
    assert all(graph.degree[v] == 3 for v in graph) and not nx.is_bipartite(graph)
    assert set(graph) == set(range(2*r*k+12*k*k))
    mates = {v: u for a, b in chosen for v, u in ((a, b), (b, a))}
    core = packet(k*r, graph, mates)
    # Even after fixing the relay outside each ladder, each ladder changes the XOR alone.
    changes = []
    for j in range(k):
        start = (2*j+1)*r
        cycle = list(range(start, start+r))
        switched = chosen ^ {edge(x, y) for x, y in pairwise(cycle + [start])}
        assert nx.is_perfect_matching(graph, switched)
        changes.append(chosen ^ switched)
        marks = {(x, x+1) for x in range(0, 2*r*k, 2)}
        assert len(chosen & marks) % 2 != len(switched & marks) % 2
    assert sum(map(len, changes)) == len(set().union(*changes))
    return core, graph, chosen, links, orig, rings


def cycles(graph, chosen, links, rings, k):
    """List common marker cycles with an edge shared across every interior cell adjacency."""
    def alternating(vertices):
        lifted = []
        for a, b in pairwise(vertices + [vertices[0]]):
            lifted.extend([links[a, b], links[b, a]])
        pairs = {edge(a, b) for a, b in pairwise(lifted + [lifted[0]])}
        assert len(pairs) == len(lifted)
        assert nx.is_perfect_matching(graph, chosen ^ pairs)
        return pairs

    faces = {}
    for i in range(1, k):
        for j in range(k):
            faces['ring', i, j] = alternating(rings[i, j])
            if i+1 < k and j+1 < k:
                a, b, c, d = rings[i, j], rings[i+1, j], rings[i+1, j+1], rings[i, j+1]
                faces['octagon', i, j] = alternating([a[1], a[2], b[0], b[1], c[3], c[0], d[2], d[3]])
    for i in range(1, k-1):
        for j in range(k-1):
            shared = faces['octagon', i, j]
            for x in (i, i+1):
                for y in (j, j+1):
                    assert len(shared & faces['ring', x, y]) == 1
    uses = Counter(v for face in faces.values() for v in {x for e in face for x in e})
    assert max(uses.values()) <= 2
    return faces


def balanced_census(k, faces):
    """Exhaust the directly visible bicolored adjacencies among the cell markers."""
    rings = [key for key in faces if key[0] == "ring"]
    adjacent = [(u, v) for u, (_, a, b) in enumerate(rings)
                for v, (_, x, y) in enumerate(rings) if u < v and abs(a-x)+abs(b-y) == 1]
    counts = Counter()
    for assignment in range(1 << len(rings)):
        if len(rings) <= 3*assignment.bit_count() <= 2*len(rings):
            cuts = sum(((assignment >> i) ^ (assignment >> j)) & 1 for i, j in adjacent)
            counts[cuts] += 1
    assert 3*min(counts) >= k-1
    print("grid side, balanced marker colorings and minimum split adjacencies", k, sum(counts.values()), min(counts))


def replay(indices, graph, chosen, faces):
    """Count the distinct realized prefix syndromes identified by crossing comparison bits."""
    used = set()
    picked = []
    for pairs in sorted(faces.values(), key=len):
        vertices = {v for e in pairs for v in e}
        if used & vertices or not (vertices & indices and vertices - indices):
            continue
        assert any((u in indices) != (v in indices) for u, v in pairs)
        picked.append(pairs)
        used |= vertices
    seen = set()
    for bits in range(1 << len(picked)):
        word = chosen.copy()
        for i, face in enumerate(picked):
            if bits >> i & 1:
                word ^= face
        assert nx.is_perfect_matching(graph, word)
        # Interior equality coordinates are all independent rows before taking differences.
        boundary = frozenset(e for e in word if (e[0] in indices) != (e[1] in indices))
        assert boundary not in seen
        seen.add(boundary)
    return len(seen)


def sector_factors(k, r, base):
    law, old, rows, _ = typed(packet(r), 0)
    weighted, direct = (PlaneShore(law, side, rows) for side in (old, old ^ ((1 << law.n) - 1)))
    even, odd = direct.count, 2
    scalar = 1 << (base.number_of_edges() - len(base) + 1 - k)
    current = [(weighted.count, 3), (3*even, 3*odd)]
    for _ in range(k-1):
        current = [(a*even + b*odd, a*odd + b*even) for a, b in current]
    return scalar, current


def widths(law, old, rows):
    n = law.n + 12*len(law.ends)
    columns = tuple(columns_of(((mask, b) for _, mask, b in rows), n))
    fiber = SimpleNamespace(columns=columns, target=sum(b << i for i, (_, _, b) in enumerate(rows)))
    info = ShoreAlphabet(law, old, fiber)
    encode = acquired_coordinates(columns)
    labels = [tuple(map(encode, row)) for row in info.labels]
    cuts = Boundaries(labels, None)
    grouped, _ = kernel_order(info.directions)
    return (max(block_profile(info.directions, grouped)[0]), cuts.width)


def connected(k, r):
    core, graph, chosen, links, base, rings = copies(k, r)
    faces = cycles(graph, chosen, links, rings, k)
    if k <= 4:
        balanced_census(k, faces)
    # Distinguish one corner in each unmodified square of this column.
    split = {max(v for e in f for v in e) for name, f in faces.items()
             if name[0] == 'ring' and name[2] == k//2}
    count = replay(split, graph, chosen, faces)
    assert count >= 2**(k-1)
    scalar, targets = sector_factors(k, r, base)
    summary = []
    for b in (0, 1):
        law, old, rows, _ = typed(core, b, swapped=True)
        spare = len(law.ends) - len(graph) - 1
        pair = []
        for j, side in enumerate((old, old ^ ((1 << law.n)-1))):
            assert "two nonunary" in rejected(lambda: GeneralShore(law, side, rows))
            model = PlaneShore(law, side, rows)
            assert len(model.constraints) == 1 and len(model.constraints[0][0]) == r*k
            assert model.signed.rank == 1 and nx.is_connected(model.graph)
            assert model.mass() == targets[j][b ^ j]*scalar*(3**spare)
            pair.append(model.mass())
        summary.append(Fraction(pair[1], sum(pair)))
    print("grid, circumference, rows, mask length, independent prefix words, previous widths, XORs",
          k, r, len(graph), k*r, count, widths(law, old, rows), summary)


if __name__ == "__main__":
    for k, r in ((2, 6), (4, 10), (6, 14)):
        connected(k, r)
