"""Enumerate endomorphisms and rank separations, independently of the rotation solver."""

from collections import Counter
from itertools import combinations, product
from operator import xor
from functools import reduce

import networkx as nx

from binary_coordinates_of_unmarked_quaternary_lines import binary_sheet_coordinates
from check_unmarked_cubic_flows_on_numbered_sat import ForkFormula, read_domains, scrambled_edges


def span(values):
    result = {0}
    for v in values:
        if v not in result:
            result.update(x ^ v for x in tuple(result))
    return result


def rank(values):
    return len(span(values)).bit_length() - 1


def ambient_coordinates(planes):
    coordinates = {0: 0}
    generators = []
    for plane in planes:
        if all(v in coordinates for v in plane):
            continue
        assert not any(v in coordinates for v in plane)
        generators.append(plane)
        for v in plane[:2]:
            bit = len(coordinates)
            coordinates.update((x ^ v, y | bit) for x, y in list(coordinates.items()))
    return coordinates, generators


def all_maps(planes):
    """Specify each basis image, including zero, then test the other planes."""
    coordinates, generators = ambient_coordinates(planes)
    encoded = [[tuple(i for i in range(2*len(generators)) if coordinates[v] >> i & 1)
                for v in plane[:2]] for plane in planes]
    options = [list(product((0, *plane), repeat=2)) for plane in generators]
    closed = [set((0, *plane)) for plane in planes]
    keep = []
    for choices in product(*options):
        images = tuple(v for pair in choices for v in pair)
        actions = []
        for plane, allowed, supports in zip(planes, closed, encoded, strict=True):
            a, b = [reduce(xor, (images[i] for i in rows), 0) for rows in supports]
            if a not in allowed or b not in allowed:
                break
            label = (0, *plane)
            actions.append((label.index(a), label.index(b)))
        else:
            keep.append(tuple(actions))
    return keep, 16**len(generators)


def local(pair, value):
    a, b = pair
    return (0, a, b, a ^ b)[value]


def fixed_free(m):
    return all(pair in ((2, 3), (3, 1)) for pair in m)


def statistics(maps):
    units = [m for m in maps if all(a and b and a != b for a, b in m)]
    cubic = [m for m in units if all(p in ((1, 2), (2, 3), (3, 1)) for p in m)
             and any(p != (1, 2) for p in m)]
    return len(maps), len(units), len(cubic), sum(map(fixed_free, maps))


def subset_rows(items, mask):
    return [v for i, group in enumerate(items) if mask >> i & 1 for v in group]


def separations(ranks, remaining):
    pieces = []
    subset = (remaining-1) & remaining
    while subset:
        other = remaining ^ subset
        if subset < other and ranks[subset] + ranks[other] == ranks[remaining]:
            pieces.append((subset, other))
        subset = (subset-1) & remaining
    return pieces


def quotient_by_equations(equations):
    pivots = {}
    def remainder(value):
        for bit in sorted(pivots, reverse=True):
            if value >> bit & 1:
                value ^= pivots[bit]
        return value
    for v, _ in equations:
        residue = remainder(v)
        if residue:
            pivots[residue.bit_length()-1] = residue
    return remainder


def prism():
    graph = nx.circular_ladder_graph(3)
    n, rows, frames, stars, printed_checks = scrambled_edges(graph, 7)
    names, fixed, equations, holes = read_domains(ForkFormula(tuple(range(1, n+1)), rows))
    assert len(rows) == 114 and len(set(frames)) == 6 and not fixed
    residual = quotient_by_equations(equations)
    lookup = {tuple(sorted(residual(x) for x in hole)): tuple(sorted(hole)) for hole in holes}
    edges = sorted(tuple(sorted(edge)) for edge in graph.edges)
    planes = []
    for j, _edge in enumerate(edges):
        a, b = (residual(1 << abs(names[2*j + t])) for t in (1, 2))
        planes.append(lookup[tuple(sorted((a, b, a ^ b)))])
    assert len(set(planes)) == len(lookup) == 9

    maps, attempted = all_maps(planes)
    assert statistics(maps) == (16, 6, 2, 2)
    assert all(len({m[i] for m in maps}) == 16 for i in range(9))
    rotations = [m for m in maps if fixed_free(m)]
    assert all(local(rotations[0][j], local(rotations[1][j], v)) == v
               for j in range(9) for v in range(4))
    projectors = [m for m in maps if all(len({0, p[0], p[1], p[0]^p[1]}) == 2
                  and all(local(p, local(p, v)) == local(p, v) for v in range(4)) for p in m)]
    assert len(projectors) == 6

    total = (1 << len(edges))-1
    primal = []
    for mask in range(total+1):
        retained = nx.Graph()
        retained.add_nodes_from(graph)
        retained.add_edges_from(e for j, e in enumerate(edges) if mask >> j & 1)
        primal.append(len(graph) - nx.number_connected_components(retained))
    cographic = [mask.bit_count() - primal[total] + primal[total^mask] for mask in range(total+1)]
    for mask in range(total+1):
        assert rank(subset_rows(planes, mask)) == 2 * cographic[mask]
    calls = 0
    for jmap, projector in product(rotations, projectors):
        axes = [[], []]
        for plane, jm, p in zip(planes, jmap, projector, strict=True):
            first = p[0] or p[1]
            axes[0].append(plane[first-1])
            axes[1].append(plane[local(jm, first)-1])
        assert rank(axes[0]+axes[1]) == 8
        for half in axes:
            for mask in range(total+1):
                assert rank(v for i, v in enumerate(half) if mask >> i & 1) == cographic[mask]
                calls += 1
    obtained = binary_sheet_coordinates(holes)
    columns = dict(zip(obtained.planes, obtained.columns, strict=True))
    assert all(rank(columns[p] for j, p in enumerate(planes) if mask >> j & 1) == cographic[mask]
               for mask in range(total+1))

    good, bad, wrong_deletion = set(), {}, {}
    for indices in combinations(range(len(edges)), 3):
        triple = sum(1 << i for i in indices)
        if cographic[triple] != 2:
            continue
        assert all(cographic[triple ^ (1 << i)] == 2 for i in indices)
        remain = total ^ triple
        split = separations(primal, remain)
        wrong_deletion[indices] = len(separations(cographic, remain))
        if split:
            bad[indices] = split
        else:
            good.add(indices)
    expected_stars = {tuple(sorted(star)) for star in stars.values()}
    spokes = tuple(i for i, (a,b) in enumerate(edges) if a < 3 <= b)
    assert good == expected_stars and set(bad) == {spokes}
    assert wrong_deletion == {t: int(t in expected_stars) for t in good | set(bad)}
    cuts, = bad[spokes]
    assert sorted(x.bit_count() for x in cuts) == [3, 3]
    assert {tuple(sorted(t)) for t in printed_checks if len(t) == 3} == {spokes}
    return attempted, calls, spokes, {k: v for k, v in wrong_deletion.items() if v}, planes


def uniform_and_disconnected():
    four = ((1, 2, 3), (4, 8, 12), (5, 10, 15), (7, 9, 14))
    maps, attempted = all_maps(four)
    assert statistics(maps) == (4, 3, 2, 2)
    assert all(len({m[i] for m in maps}) == 4 for i in range(4))
    assert all(not any(len({0,a,b,a^b}) == 2 for a,b in m) for m in maps)
    for k in range(4):
        remaining = four[:k]+four[k+1:]
        actual, _ = all_maps(remaining)
        assert statistics(actual) == (16, 6, 2, 2)
        assert rank(binary_sheet_coordinates(remaining).columns) == 2
    try:
        binary_sheet_coordinates(four)
    except ValueError as exc:
        assert "binary subfield" in str(exc)
    else:
        raise AssertionError("the four-point line was accepted")
    two = (*four[:3], (16,32,48))
    separate, size = all_maps(two)
    assert statistics(separate) == (256, 36, 8, 4)
    return attempted, size


if __name__ == "__main__":
    attempted, calls, spokes, raw_deletions, _ = prism()
    print("prism basis-image tables", attempted, "subset ranks across all complementary axes", calls)
    print("spokes", spokes, "raw cographic deletion separations", raw_deletions)
    print("four-point and two-component basis-image tables", uniform_and_disconnected())
