"""Enumerate the degree-five triangle surfaces and test all cancelled-pair signings."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import networkx as nx


def sides(faces):
    incident = defaultdict(list)
    for face in faces:
        for side in combinations(face, 2):
            incident[side].append(face)
    return incident


def canonical(faces):
    """An ordered root triangle fixes the entire labeling of a closed connected mesh."""
    incident = sides(faces)
    if any(len(adjacent) != 2 for adjacent in incident.values()):
        raise ValueError("expected two different faces per edge")
    best = None
    for initial in faces:
        for order in permutations(initial):
            labels = {v: i for i, v in enumerate(order)}
            reached = {initial}
            queue = deque([order])
            while queue:
                a, b, c = queue.popleft()
                for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
                    for face in incident[tuple(sorted((u, v)))]:
                        if w in face or face in reached:
                            continue
                        z = next(x for x in face if x not in (u, v))
                        labels.setdefault(z, len(labels))
                        reached.add(face)
                        queue.append((v, u, z))
            if len(reached) != len(faces):
                raise ValueError("disconnected face adjacency")
            record = tuple(sorted(tuple(sorted(labels[x] for x in face)) for face in faces))
            if best is None or record < best:
                best = record
    return best


def surfaces():
    levels = {4: {tuple(combinations(range(4), 3))}}
    for n in range(4, 11):
        result = set()
        for faces in levels[n]:
            degree = Counter(v for face in faces for v in face)
            for face in faces:
                if all(degree[v] < 5 for v in face):
                    new_faces = set(faces) - {face}
                    new_faces.update((u, v, n) for u, v in combinations(face, 2))
                    result.add(canonical(new_faces))
            for (u, v), adjacent in sides(faces).items():
                a, b = [next(x for x in face if x not in (u, v)) for face in adjacent]
                if max(degree[a], degree[b]) < 5:
                    new_faces = set(faces) - set(adjacent)
                    for x in (u, v):
                        for y in (a, b):
                            new_faces.add(tuple(sorted((x, y, n))))
                    result.add(canonical(new_faces))
        levels[n + 1] = result
    icosahedron = nx.icosahedral_graph()
    faces = {tuple(sorted((u, v, w))) for u, v in icosahedron.edges
             for w in set(icosahedron[u]) & set(icosahedron[v])}
    levels[12] = {canonical(faces)}
    return levels


def normalized_signs(faces):
    """Solve one gauge of the pair-cancellation equations by binary elimination."""
    incident = sides(faces)
    if len(incident) % 2:
        return None
    positions = {(face, v): 3 * j + i for j, face in enumerate(faces) for i, v in enumerate(face)}
    right = 1 << (3 * len(faces))
    equations = [1 << positions[face, face[0]] for face in faces]
    for edge, adjacent in incident.items():
        mask = sum(1 << positions[face, v] for face in adjacent for v in edge)
        equations.append(right | mask)
    for u, v in nx.minimum_spanning_edges(nx.Graph(list(incident)), data=False):
        face = incident[tuple(sorted((u, v)))][0]
        equations.append((1 << positions[face, u]) | (1 << positions[face, v]))
    pivots = {}
    for value in equations:
        while value & (right - 1):
            pivot = (value & -value).bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
        else:
            if value:
                return None
    if len(pivots) != 3 * len(faces):
        raise ArithmeticError("site and face gauges did not determine the relative signs")
    word = 0
    for pivot in sorted(pivots, reverse=True):
        row = pivots[pivot]
        bit = ((row & word).bit_count() + bool(row & right)) % 2
        word |= bit << pivot
    return tuple(tuple((v + 1) * (-1 if word >> positions[face, v] & 1 else 1)
                       for v in face) for face in faces)


def orientation_cover(rows):
    """Count all face orientations with a perfect word via an exact bitset union."""
    s = len(rows)
    volume = 1 << s
    universe = (1 << volume) - 1
    orientations = []
    for j in range(s):
        run = 1 << j
        zeros = universe // ((1 << run) + 1)
        orientations.append((zeros, universe ^ zeros))
    n = max(abs(v) for row in rows for v in row)
    covered = 0
    for word in range(1 << n):
        available = universe
        monochrome = 0
        for j, row in enumerate(rows):
            truth = [(word >> (abs(v) - 1) & 1) ^ (v < 0) for v in row]
            if truth[0] == truth[1] == truth[2]:
                available &= orientations[j][1 - truth[0]]
                monochrome += 1
        if 4 * monochrome != s:
            raise ArithmeticError("the signed face table lost its constant monochrome count")
        covered |= available
        if covered == universe:
            return volume, volume, word + 1
    return covered.bit_count(), volume, 1 << n


def check_all_surfaces():
    from gaussian_witnesses_on_signed_ordinary_triples import loss

    levels = surfaces()
    assert [len(levels[n]) for n in range(4, 13)] == [1, 1, 2, 2, 2, 1, 1, 0, 1]
    tested = direct = 0
    rng = Random(593301)
    for n, shapes in levels.items():
        for faces in sorted(shapes):
            rows = normalized_signs(faces)
            if rows is None:
                assert len(sides(faces)) % 2
                continue
            for edge, adjacent in sides(faces).items():
                signs = []
                for face in adjacent:
                    row = rows[faces.index(face)]
                    signs.append(sum(row[face.index(v)] < 0 for v in edge) % 2)
                assert signs[0] != signs[1]
            count, volume, _ = orientation_cover(rows)
            assert count == volume == 1 << len(rows)
            tested += volume
            masks = range(volume) if n <= 6 else [rng.randrange(volume) for _ in range(32)]
            for mask in masks:
                signed = [tuple(-v if mask >> j & 1 else v for v in row) for j, row in enumerate(rows)]
                assert any(loss(signed, dict(enumerate(bits, 1))) == 0
                           for bits in product(range(2), repeat=n))
                direct += 1
    return tested, direct


def independent_site_prices():
    """Optimize one site with arbitrary signed neighboring pairs on its link cycle."""
    counts, minima = [], []
    for degree in (3, 4, 5):
        minimum = None
        count = 0
        for gauge in range(1 << degree):
            critical = [[j for j in range(degree)
                         if not (bits >> j & 1)
                         and (bits >> ((j + 1) % degree) & 1) == (gauge >> j & 1)]
                        for bits in range(1 << degree)]
            for root_signs in range(1 << (degree - 1)):
                mean = Fraction(sum(abs(sum(1 - 2 * (root_signs >> j & 1) for j in hits))
                                    for hits in critical), 1 << degree)
                minimum = mean if minimum is None else min(mean, minimum)
                count += 1
        counts.append(count)
        minima.append(minimum)
    assert minima == [Fraction(1, 4), Fraction(1, 4), Fraction(3, 8)]
    graph = nx.icosahedral_graph()
    assert any(not any(graph.has_edge(u, v) for u, v in combinations(triple, 2))
               for triple in combinations(graph, 3))
    assert Fraction(20, 8) - 3 * minima[-1] / 2 == Fraction(31, 16)
    return counts, minima


if __name__ == "__main__":
    print("All face reversals, independent literal assignments", check_all_surfaces(), flush=True)
    print("Signed links and minimum absolute local fields", independent_site_prices(), flush=True)
