"""Check surface correction and conductor formulas on cyclic voltage maps."""
from math import gcd
from random import Random

from cyclic_graph_jacobians import laplacian
from semilinear_shift_grouping import independent


def rank(rows):
    return len(independent(rows))


def trace_walks(rotation, labels, medial=False):
    # A dart points along its edge away from its incident vertex.
    successor = {}
    for row in rotation:
        for i, dart in enumerate(row):
            for side in (-1, 1):
                successor[dart, side] = row[(i + side) % len(row)]
    pending = {(dart, side) for dart in range(2 * len(labels))
               for side in ((1, -1) if medial else (1,))}
    result = []
    while pending:
        dart, side = start = min(pending)
        gain = chain = 0
        while (dart, side) in pending:
            pending.remove((dart, side))
            gain += labels[dart // 2] * (1 if dart % 2 == 0 else -1)
            chain ^= 1 << (dart // 2)
            dart = successor[dart ^ 1, side]
            if medial:
                side = -side
        assert (dart, side) == start
        result.append((gain, chain))
    return result


def lift(rotation, edges, labels, sheets):
    edge_count = len(edges)
    lifted_edges = [(a * sheets + i, b * sheets + (i + weight) % sheets)
                    for i in range(sheets) for (a, b), weight in zip(edges, labels)]
    lifted_rotation = []
    for row in rotation:
        for i in range(sheets):
            lifted_row = []
            for dart in row:
                origin = i if dart % 2 == 0 else (i - labels[dart // 2]) % sheets
                lifted_row.append(2 * origin * edge_count + dart)
            lifted_rotation.append(lifted_row)
    return lifted_rotation, lifted_edges


def check(rotation, edges, labels, sheets):
    base_faces = trace_walks(rotation, labels)
    base_strands = trace_walks(rotation, labels, True)  # both orientations
    cycles = sum(gcd(sheets, s) for s, _ in base_strands) // 2
    faces = sum(gcd(sheets, s) for s, _ in base_faces)
    vertices = len(rotation) * sheets
    lifted_rotation, lifted_edges = lift(rotation, edges, labels, sheets)
    zero = [0] * len(lifted_edges)
    face_rows = [row for _, row in trace_walks(lifted_rotation, zero)]
    strand_rows = [row for _, row in trace_walks(lifted_rotation, zero, True)]
    assert (len(face_rows), len(strand_rows)) == (faces, 2 * cycles)
    cuts = [0] * vertices
    for i, (a, b) in enumerate(lifted_edges):
        cuts[a] ^= 1 << i
        cuts[b] ^= 1 << i
    harmonic = vertices - rank(laplacian(vertices, lifted_edges))
    bicycle = harmonic - 1
    u = bicycle - (rank(cuts) + rank(face_rows) - rank(cuts + face_rows))
    v = rank(face_rows + strand_rows) - rank(face_rows)
    twice_genus = 2 - vertices + len(lifted_edges) - faces
    assert 0 <= u <= twice_genus and 0 <= v <= twice_genus
    assert bicycle == cycles - 1 + u - v

    h = len(edges) - len(rotation) - sum(s % sheets == 0 for s, _ in base_faces)
    if h == 0:
        base_nullity = len(rotation) - rank(laplacian(len(rotation), edges))
        assert harmonic == cycles - len(base_strands) // 2 + base_nullity
    else:
        assert h > 0 and sum(gcd(j, sheets) == 1 for j in range(sheets)) <= twice_genus
    # Recover the entire H1 from Euler characteristics of character spaces.
    base_h1 = 2 - len(rotation) + len(edges) - len(base_faces)
    mode_h1 = base_h1
    for i in range(1, sheets):
        order = sheets // gcd(sheets, i)
        fiber = len(edges) - len(rotation) - sum(s % order == 0 for s, _ in base_faces)
        assert 0 <= fiber <= h
        mode_h1 += fiber
    assert mode_h1 == twice_genus
    return h == 0, u - v


def main():
    rng = Random(903526)
    zero = positive = negative = count = 0
    for _ in range(110):
        n = rng.randrange(1, 6)
        edges = [(i, rng.randrange(i)) for i in range(1, n)]
        labels = [0] * len(edges)
        for j in range(rng.randrange(1, 7)):
            edges.append((rng.randrange(n), rng.randrange(n)))
            labels.append(1 if j == 0 else rng.randrange(-16, 17))
        rotation = [[] for _ in range(n)]
        for i, (a, b) in enumerate(edges):
            rotation[a].append(2 * i)
            rotation[b].append(2 * i + 1)
        for row in rotation:
            rng.shuffle(row)
        for sheets in (3, 5, 9, 15):
            flat, error = check(rotation, edges, labels, sheets)
            zero += flat
            positive += error > 0
            negative += error < 0
            count += 1
    assert min(zero, positive, negative) > 0
    print(f"{count} connected maps, {zero} primitive homology-free cases, "
          f"{positive} positive and {negative} negative medial corrections")


if __name__ == "__main__":
    main()
