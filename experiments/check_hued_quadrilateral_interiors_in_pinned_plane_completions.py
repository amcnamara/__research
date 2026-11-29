"""Compare hued disk replacements to full planar colorings, counts, and native witnesses."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import networkx as nx
import z3

from check_regular_completions_on_half_clique_permissions import literal_colorings
from check_surface_four_color_queries_for_pinned_plane_completions import ordinary_words
from hued_quadrilateral_interiors_in_pinned_plane_completions import HuedDisk, solve
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from prescribed_edges_in_plane_cubic_even_factors import PlanePins, edge
from regular_completions_on_half_clique_permissions import color_from_half_set, factor_cycles


def double_fan(length):
    path = list(range(2, length+3))
    graph = nx.path_graph(path)
    graph.add_edges_from((tip, v) for tip in (0, 1) for v in path)
    return graph, (0, path[0], 1, path[-1])


def heights(hues, values):
    steps = ((0, 0), (1, 0), (0, 1), (-1, -1))
    return tuple(sum((1 if (hues[i]-hues[i-1]) % 3 == 1 else -1)
                     * steps[values[i]^values[i-1]][axis] for i in range(4))
                 for axis in range(2))


def local_words():
    result = Counter()
    inputs = [double_fan(n) for n in range(1, 11)]
    for graph in nx.graph_atlas_g():
        if len(graph) < 5 or graph.number_of_edges() != 3*len(graph)-6:
            continue
        planar, rot = nx.check_planarity(graph)
        if planar:
            for v in graph:
                if graph.degree(v) == 4:
                    source = graph.copy()
                    source.remove_node(v)
                    inputs.append((source, tuple(rot.neighbors_cw_order(v))))
    for graph, ring in inputs:
        disk = HuedDisk.recognize(graph, ring)
        used_three = next((word for word in ordinary_words(graph)
                           if len(set(word.values())) <= 3), None) if len(graph) <= 8 else True
        assert (disk is not None) == (used_three is not None)
        if disk is None:
            result["odd-interior rejections"] += 1
            continue
        representative = disk.representative()
        assert nx.check_planarity(representative)[0]
        hues = tuple(disk.hue[v] for v in disk.rim)
        for w in product(range(4), repeat=4):
            boundary = dict(zip(disk.rim, w, strict=True))
            witness = disk.extend(w)
            native = next(ordinary_words(graph, boundary), None)
            small = next(ordinary_words(representative, boundary), None)
            assert (witness is not None) == (native is not None) == (small is not None)
            if all(w[i] != w[i-1] for i in range(4)):
                consistent = all(boundary[a] != boundary[b] for a, b in graph.edges
                                 if a in boundary and b in boundary)
                assert disk.admits(w) == (consistent and heights(hues, w) == (0, 0))
                result["integer boundary integrals"] += 1
            if witness is not None:
                assert set(witness) == set(graph) and all(witness[v] == c for v, c in boundary.items())
                assert all(witness[a] != witness[b] for a, b in graph.edges)
                result["full disk lifts"] += 1
            result["boundary words against both ordinary graphs"] += 1
        result["recognized disks"] += 1
    for length in range(1, 15):
        graph, rim = double_fan(length)
        # Count from an independent full assignment enumeration for each color orbit.
        for w in ((0,1,0,1), (0,1,0,2), (0,1,2,1), (0,1,2,3)):
            amount = sum(1 for _ in ordinary_words(graph, dict(zip(rim, w, strict=True))))
            if w[0] == w[2]:
                end = 2 if w[1] == w[3] else -1
                expected = (2**length + end*(-1)**length)//3
            else:
                expected = int((w[1] == w[3]) == (length % 2 == 0))
            assert amount == expected
            result["literal extension counts"] += 1
            result["complete counted extensions"] += amount
    return result


def flag_disk(side, alternating):
    grid = nx.grid_2d_graph(side+1, side+1)
    names = {p:i for i, p in enumerate(sorted(grid))}
    cycles = [[(i,j), (i+1,j), (i+1,j+1), (i,j+1)]
              for i in range(side) for j in range(side)]
    exterior = ([(i,0) for i in range(side)] + [(side,j) for j in range(side)]
                + [(i,side) for i in range(side,0,-1)] + [(0,j) for j in range(side,0,-1)])
    cycles.append(exterior)
    centers = {edge(names[a],names[b]):i+len(names) for i, (a,b) in enumerate(grid.edges)}
    targets = defaultdict(list)
    triangles = []
    for j, cycle in enumerate(cycles, start=len(names)+len(centers)):
        for p, q in zip(cycle, cycle[1:]+cycle[:1], strict=True):
            a, b = names[p], names[q]
            center = centers[edge(a, b)]
            targets[center].append(j)
            triangles.extend(((a, center, j), (b, center, j)))
    x = side//2
    a, b = names[x, x], names[x+1, x]
    middle = centers[edge(a, b)]
    left, right = targets[middle]
    if alternating:
        return [row for row in triangles if middle not in row], (a, left, b, right)
    return [row for row in triangles if not {middle, left} <= set(row)], (a, middle, b, left)


def joint_instance(length, side, alternating, rng, many=False):
    top, bottom = length, length+1
    centers = list(range(3, length-1, 4)) if many else [3]
    omitted = {i for t in centers for i in (t-1,t)}
    rows = [(pole, i, (i+1)%length) for i in range(length) for pole in (top, bottom)
            if pole != bottom or i not in omitted]
    fresh = length+2
    for j,t in enumerate(centers):
        boundary = (t-1, bottom, t+1, t)
        patch, square = flag_disk(side, bool(alternating) ^ bool(j%2))
        rename = dict(zip(square, boundary, strict=True))
        for row in patch:
            for v in row:
                if v not in rename:
                    rename[v] = fresh
                    fresh += 1
            rows.append(tuple(rename[v] for v in row))
    incident = defaultdict(list)
    for f, tri in enumerate(rows):
        for a, b in combinations(tri, 2):
            incident[edge(a, b)].append(f)
    shuffled = list(range(len(rows)))
    rng.shuffle(shuffled)
    assert all(len(pair) == 2 for pair in incident.values())
    ports = {e:edge(shuffled[f], shuffled[g]) for e, (f,g) in incident.items()}
    cubic = nx.Graph(list(ports.values()))
    no = frozenset(ports[edge(top,i)] for i in range(length))
    yes = (no-{ports[edge(top,0)]}) | {ports[edge(bottom,1)]}
    # The simple dual has no nonfacial triangles, including across the seam.
    face_graph = nx.Graph(list(ports))
    assert sum(nx.triangles(face_graph).values())//3 == len(rows)
    return PlanePins(cubic), no, yes


def direct_decision(plane, pins):
    variables = [z3.BitVec("s"+str(v), 2) for v in range(len(plane.faces))]
    solver = z3.Solver()
    for e, (a, b) in plane.dual.items():
        solver.add(variables[a] != variables[b])
        if e in pins:
            solver.add(variables[a]^variables[b] != 1)
    return solver.check() == z3.sat


def small_cores():
    result = Counter()
    rng = Random(801)
    for graph in (nx.complete_graph(4), nx.circular_ladder_graph(3), nx.cubical_graph()):
        plane = PlanePins(graph)
        masks = list(plane.dual)
        words = list(literal_colorings(graph))
        menu = range(1 << len(masks)) if len(masks) <= 9 else [rng.getrandbits(len(masks)) for _ in range(64)]
        for mask in menu:
            pins = {e for j,e in enumerate(masks) if mask >> j & 1}
            good = any(all(w[e] != 2 for e in pins) for w in words)
            for compressed in (False, True):
                check = solve(plane, pins, 8, compress=compressed)
                assert check.yes == good
                if good:
                    colors, factor, half = check.native
                    assert color_from_half_set(graph, factor, half) == colors and pins <= factor
                result["small compressed and ordinary decisions"] += 1
    return result


def wide_cores():
    result = Counter()
    rng = Random(820)
    for length, side in ((5,2), (7,3), (9,4), (13,6), (17,8)):
        for alternating in (False, True):
            plane, no, yes = joint_instance(length, side, alternating, rng)
            for answer, pins in ((False,no), (True,yes)):
                assert len(pins) == length
                reference = plane.legal(pins)
                assert reference is not None and pins <= reference
                assert direct_decision(plane, pins) == answer
                resolved = solve(plane, pins, 4)
                assert resolved.yes == answer and resolved.core_size <= length+2
                assert resolved.width <= 4 and resolved.disks
                assert resolved.disks[0].alternating == alternating
                raw = solve(plane, pins, 4, compress=False)
                assert raw.width > 4 and raw.yes is None
                result["largest full measured width"] = max(result["largest full measured width"], raw.width)
                result["largest cubic side"] = max(result["largest cubic side"], len(plane.graph))
                result["large signed decisions"] += 1
                result["compressed disk interiors"] += len(plane.faces)-resolved.core_size
                if answer:
                    colors, factor, half = resolved.native
                    assert color_from_half_set(plane.graph, factor, half) == colors and pins <= factor
                else:
                    rings = factor_cycles(len(plane.graph), reference)
                    assert any(len(r)%2 for r in rings)
                    odd = [r for r in rings if len(r)%2]
                    half = {v for r in rings if len(r)%2 == 0 for v in r[::2]}
                    for i, r in enumerate(odd):
                        half.update(r[int(i < len(odd)//2)::2])
                    assert 2*len(half) == len(plane.graph)
                    factor = reference
                if side <= 3:
                    word, rows, loss = packed_native_word(len(plane.graph), half, factor)
                    assert (loss == 0) == answer and word.sites > 0
                    result["complete native words"] += 1
                    result["numbered native rows"] += rows
    for length in (9, 13, 17):
        plane, no, yes = joint_instance(length, 3, True, rng, many=True)
        for answer, pins in ((False,no), (True,yes)):
            resolved = solve(plane, pins, 4)
            assert resolved.yes == answer and resolved.width <= 4 and direct_decision(plane, pins) == answer
            large_disks = [d for d in resolved.disks if len(d.graph)>8]
            assert len(large_disks) == len(range(3,length-1,4))
            assert len(set.intersection(*(set(d.rim) for d in large_disks))) == 1
            if answer:
                colors, factor, half = resolved.native
                assert color_from_half_set(plane.graph, factor, half) == colors and pins <= factor
            result["interiors with a common boundary vertex"] += len(large_disks)
    return result


if __name__ == "__main__":
    for test in (local_words, small_cores, wide_cores):
        print(test.__name__, dict(test()), flush=True)
