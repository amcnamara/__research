"""Decode hidden shared NAE words and check finite polar ranks on affine flats."""

from collections import Counter, defaultdict, deque
from itertools import combinations, permutations
from math import isqrt
from random import Random


def template(side):
    faces = []
    for a, b, c in combinations(range(4), 3):
        def point(i, j):
            coords = [0] * 4
            coords[a], coords[b], coords[c] = side - i - j, i, j
            return tuple(coords)

        for i in range(side):
            for j in range(side - i):
                faces.append((point(i, j), point(i + 1, j), point(i, j + 1)))
                if i + j + 1 < side:
                    faces.append((point(i + 1, j), point(i, j + 1), point(i + 1, j + 1)))
    return faces


def make_instance(size, side, scales, rng):
    word = [rng.randrange(2) for _ in range(size)]
    faces = template(side)
    corners = [tuple(side * (i == j) for i in range(4)) for j in range(4)]
    rows = []
    next_site = size
    for scale in scales:
        for start in range(size):
            shared = [(start + scale * x) % size for x in (0, 1, 3, 7)]
            site = dict(zip(corners, shared))
            for coord in sorted({v for face in faces for v in face} - set(corners)):
                site[coord] = next_site
                next_site += 1
            shifts = {v: rng.randrange(2) for v in site}
            balanced = [0, 0, 1, 1]
            rng.shuffle(balanced)
            for v, i, bit in zip(corners, shared, balanced):
                shifts[v] = word[i] ^ bit
            for face in faces:
                flip = rng.randrange(2)
                row = [(site[v], shifts[v] ^ flip) for v in face]
                rng.shuffle(row)
                rows.append(row)
    perm = list(range(next_site))
    rng.shuffle(perm)
    rng.shuffle(rows)
    return [[(perm[i], bit) for i, bit in row] for row in rows], dict(zip(perm, word))


def opposite_table(faces):
    edge_faces = defaultdict(list)
    for i, face in enumerate(faces):
        for pair in combinations(sorted(face), 2):
            edge_faces[pair].append(i)
    assert all(len(pair) == 2 for pair in edge_faces.values())
    return {i: {tuple(sorted(pair)): (u ^ v ^ i) for pair in combinations(face, 2)
                for u, v in [edge_faces[tuple(sorted(pair))]]}
            for i, face in enumerate(faces)}


def components(neighbors):
    remaining = set(neighbors)
    while remaining:
        root = remaining.pop()
        component = [root]
        for i in component:
            for other in neighbors[i].values():
                if other in remaining:
                    remaining.remove(other)
                    component.append(other)
        yield component


def match_patch(model, faces):
    model_neighbors = opposite_table(model)
    actual_neighbors = opposite_table(faces)
    target = 0
    # The first observed face can map to any oriented template face.
    for root, source in enumerate(model):
        for orient in permutations(faces[target]):
            mapping = dict(zip(source, orient))
            vertex_set = set(orient)
            stack = deque([(root, target)])
            matched = {root: target}
            good = True
            while stack and good:
                old, new = stack.popleft()
                for edge, neighbor in model_neighbors[old].items():
                    image_edge = tuple(sorted(mapping[v] for v in edge))
                    image = actual_neighbors[new][image_edge]
                    third = next(v for v in model[neighbor] if v not in edge)
                    site = next(v for v in faces[image] if v not in image_edge)
                    if (third in mapping and mapping[third] != site
                            or third not in mapping and site in vertex_set
                            or neighbor in matched and matched[neighbor] != image):
                        good = False
                        break
                    mapping[third] = site
                    vertex_set.add(site)
                    if neighbor not in matched:
                        matched[neighbor] = image
                        stack.append((neighbor, image))
            if good and len(set(matched.values())) == len(faces):
                return mapping
    raise AssertionError("unrecognized patch")


def patch_shifts(rows):
    at = defaultdict(list)
    for i, row in enumerate(rows):
        for v, sign in row:
            at[v].append((i, sign))
    root = rows[0][0][0]
    shifts = {root: 0}
    flips = {}
    queue = deque([root])
    while queue:
        v = queue.popleft()
        for i, observed in at[v]:
            flip = shifts[v] ^ observed
            if i in flips:
                assert flips[i] == flip
                continue
            flips[i] = flip
            for u, sign in rows[i]:
                value = sign ^ flip
                if u not in shifts:
                    shifts[u] = value
                    queue.append(u)
                assert shifts[u] == value
    return shifts


def affine_solve(equations):
    pivots = {}
    for mask, rhs in equations:
        while mask:
            p = mask.bit_length() - 1
            if p not in pivots:
                pivots[p] = mask, rhs
                break
            row, sign = pivots[p]
            mask ^= row
            rhs ^= sign
        assert mask or not rhs
    solution = 0
    for p, (row, rhs) in sorted(pivots.items()):
        solution |= (rhs ^ ((row & solution).bit_count() & 1)) << p
    return solution, len(pivots)


def fails(row, word):
    return len({word.get(v, 0) ^ bit for v, bit in row}) == 1


def decode(rows):
    faces = [tuple(v for v, _ in row) for row in rows]
    patches = list(components(opposite_table(faces)))
    equations = []
    shared = set()
    for patch in patches:
        degrees = Counter(v for i in patch for v in faces[i])
        corners = [v for v, count in degrees.items() if count == 3]
        assert len(corners) == 4 and set(degrees.values()) <= {3, 6}
        shared.update(corners)
        equations.append((sum(1 << v for v in corners), sum(fails(rows[i], {}) for i in patch) % 2))
    solution, rank = affine_solve(equations)
    assert rank == len(shared) - 1
    word = {v: solution >> v & 1 for v in shared}
    for patch in patches:
        side = isqrt(len(patch) // 4)
        shifts = patch_shifts([rows[i] for i in patch])
        mapping = match_patch(template(side), [faces[i] for i in patch])
        corners = [mapping[tuple(side * (i == j) for i in range(4))] for j in range(4)]
        bits = [word[v] ^ shifts[v] for v in corners]
        assert sum(bits) == 2
        for coord, v in mapping.items():
            value = shifts[v] ^ (sum(a * b for a, b in zip(coord, bits)) % 2)
            assert v not in word or value == word[v]
            word[v] = value
    assert all(not fails(row, word) for row in rows)
    return word, len(patches)


def local_rank_mod_five(side):
    faces = template(side)
    sites = sorted({v for face in faces for v in face})
    index = {v: i for i, v in enumerate(sites)}
    pivots = {}
    for face in faces:
        row = {index[v]: 1 for v in face}
        while row:
            p = min(row)
            if p not in pivots:
                inv = pow(row[p], -1, 5)
                pivots[p] = {v: value * inv % 5 for v, value in row.items()}
                break
            coeff = row[p]
            for k, value in pivots[p].items():
                row[k] = (row.get(k, 0) - value * coeff) % 5
                if not row[k]:
                    del row[k]
    assert len(pivots) == len(sites)


def polar_test():
    # Compute all affine spaces through zero via reduced binary bases.
    # A translate has exactly the same restricted polar.
    triples = [(0, 1, 2), (2, 3, 4), (1, 5, 6)]
    n = 7
    observations = transcripts = later = 0
    all_words = (1 << (1 << n)) - 1
    linear_tables = [sum(1 << w for w in range(1 << n) if (w & mask).bit_count() % 2)
                     for mask in range(1 << n)]
    affine_tables = linear_tables + [all_words ^ table for table in linear_tables]
    failure_tables = [0]
    for i, triple in enumerate(triples):
        failed = sum(1 << w for w in range(1 << n)
                     if len({((w >> v) ^ (i + j)) & 1 for j, v in enumerate(triple)}) == 1)
        failure_tables += [failed ^ table for table in failure_tables]
    eligible_cache = {}

    def closure(points, k):
        seen = rounds = 0
        while points:
            if points not in eligible_cache:
                restrictions = {table & points for table in affine_tables}
                eligible_cache[points] = [m for m, table in enumerate(failure_tables)
                                          if table & points in restrictions]
            before = seen
            survive = points
            for mask in eligible_cache[points]:
                seen |= mask
                survive &= ~failure_tables[mask]
            assert seen.bit_count() <= k
            if survive:
                assert points.bit_count() >= survive.bit_count()
                assert survive.bit_count() >= 1 << max(0, n - k - seen.bit_count())
            if seen != before:
                rounds += 1
            if survive == points:
                break
            points = survive
        return rounds >= 2

    polars = []
    for mask in range(1 << len(triples)):
        matrix = [0] * n
        for i, triple in enumerate(triples):
            if mask >> i & 1:
                for a, b in combinations(triple, 2):
                    matrix[a] ^= 1 << b
                    matrix[b] ^= 1 << a
        assert affine_solve((row, 0) for row in matrix)[1] == 2 * mask.bit_count()
        polars.append(matrix)
    for k in range(3):
        for pivots in combinations(range(n), k):
            free = [v for v in range(n) if v not in pivots]
            entries = [(i, v) for i, p in enumerate(pivots) for v in free if v > p]
            for fill in range(1 << len(entries)):
                constraints = [1 << p for p in pivots]
                for j, (i, v) in enumerate(entries):
                    constraints[i] |= ((fill >> j) & 1) << v
                basis = [(1 << v) | sum(((row >> v) & 1) << p for p, row in zip(pivots, constraints))
                         for v in free]
                union = 0
                count = 0
                for mask, matrix in enumerate(polars):
                    if all(sum((matrix[j] & a).bit_count() for j in range(n) if b >> j & 1) % 2 == 0
                           for a, b in combinations(basis, 2)):
                        assert mask.bit_count() <= k
                        union |= mask
                        count += 1
                assert count <= 1 << k and union.bit_count() <= 2 * k
                observations += 1
                for rhs in range(1 << k):
                    points = all_words
                    for i, row in enumerate(constraints):
                        points &= linear_tables[row] if rhs >> i & 1 else all_words ^ linear_tables[row]
                    later += closure(points, k)
                    transcripts += 1
    assert later
    return observations, transcripts, later


def main():
    rng = Random(173291)
    for size, side, scales in [(16, 1, [1]), (16, 5, [1]), (16, 7, [1]), (128, 1, [1, 9])]:
        rows, planting = make_instance(size, side, scales, rng)
        word, count = decode(rows)
        assert len({word[v] ^ bit for v, bit in planting.items()}) == 1
        local_rank_mod_five(side)
        print(f"N={size}, h={side}, patches={count}, minimum affine mask={4*side*side}, "
              f"sites={len(word)}, passed original clauses={len(rows)}")
    spaces, transcripts, later = polar_test()
    print(f"Forest direction spaces={spaces}, seeded flats through full closure={transcripts}, "
          f"flats gaining fresh clauses after the first round={later}")


if __name__ == "__main__":
    main()
