"""Check paired-minor support projections and sound shifts on signed switch graphs."""

from itertools import product

from listing_live_walsh_modes_of_a_signed_pfaffian import evaluate, planar_switch, positive_ladder


def nonsingular(matrix):
    """Gaussian elimination over F3 on a fresh principal submatrix."""
    for i in range(len(matrix)):
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            return False
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        for j in range(i + 1, len(matrix)):
            if matrix[j][i]:
                factor = matrix[j][i] * matrix[i][i] % 3
                matrix[j][i:] = [(a - factor * b) % 3 for a, b in zip(matrix[j][i:], matrix[i][i:])]
    return True


def paired_minor_exists(model, pins):
    # Enumerate the paired sets only as a small independent test of the reduction.
    order, edges = model
    matrix = [[0] * order for _ in range(order)]
    free = []
    for u, v, weight, switch in edges:
        if switch and switch[0] and switch[1]:
            value = pins[switch[0] - 1]
            if value is None:
                free.append((u, v))
                continue
            weight = weight * value % 3
        matrix[u][v] = (matrix[u][v] + weight) % 3
        matrix[v][u] = -matrix[u][v] % 3
    assert len({vertex for edge in free for vertex in edge}) == 2 * len(free)
    for mask in range(1 << len(free)):
        removed = {v for j, edge in enumerate(free) if mask >> j & 1 for v in edge}
        keep = [j for j in range(order) if j not in removed]
        if nonsingular([[matrix[a][b] for b in keep] for a in keep]):
            return True
    return False


def strip_controls():
    tally = 0
    for width in (3, 5):
        graph = planar_switch(positive_ladder(width))
        points = {word: evaluate(graph, word) for word in product((1, 2), repeat=width)}
        prefixes = {(2,) * i + (1,) * (width - i) for i in range(width + 1)}
        assert {word for word, value in points.items() if value} == prefixes
        faces = list(product((None, 1, 2), repeat=width))
        if width == 5:
            faces = faces[::5]
        for face in faces:
            expected = any(value and all(bit is None or bit == x for bit, x in zip(face, word))
                           for word, value in points.items())
            assert paired_minor_exists(graph, face) == expected
        tally += len(faces)
        replies = [evaluate(graph, None, h) for h in range(1 << width)]
        if width == 5:
            assert replies[0] == 0 and sum(bool(v) for v in replies) == 21
            assert all(replies[0] * value % 3 == 0 for value in replies)
    return tally


def native_bit_panels():
    fixed = ([(0, 6), (10, 6), (5, 6.7), (5, 6.2)], [0, 1],
             [((0, 1, 2), (1, 1, 1), (5, 7)),
              ((0, 1, 3), (1, 1, 1), (5, 6.06)),
              ((2, 3, 1), (1, 1, 1), (6.5, 6.28))])
    free = ([(0, 1), (10, 1), (5, 3)], [0, 1],
            [((0, 1, 2), (1, 1, 1), (5, 2))])
    for specification, expected in ((fixed, {0}), (free, {0, 1})):
        for twist in (0, 1):
            model = planar_switch(specification, site_twist=twist)
            observed = {x for x in range(2) if evaluate(model, (1 + x,))}
            assert observed == {x ^ twist for x in expected}


def relative(word):
    first = word & 1
    second = (word >> 1) & 1
    third = (word >> 2) & 1
    return (first ^ second) | ((first ^ third) << 1)


def local_gauges():
    checks = 0
    for mask in range(1, 256):
        support = [x for x in range(8) if mask >> x & 1]
        projection = {relative(x) for x in support}
        for signs in range(8):
            forbidden = {p ^ relative(signs) for p in projection}
            allowed = set(range(4)) - forbidden
            if len(projection) >= 2 and allowed:
                assert all(x ^ y ^ z in allowed for x, y, z in product(allowed, repeat=3))
            for shift in range(8):
                direct = all((x ^ signs ^ shift) not in (0, 7) for x in support)
                assert direct == (relative(shift) in allowed)
                checks += 1
    return checks


def cycle_controls():
    # Fixed 0,1,2 and independently free 3,4,5 on the three edges.
    rows = [(0, 1, 3), (1, 2, 4), (2, 0, 5)]
    support = [value << 3 for value in range(8)]
    def extract(word, row):
        return sum(((word >> v) & 1) << i for i, v in enumerate(row))
    for negative in (0, 1):
        polarities = [0, 0, negative]
        def legal(word):
            return all((extract(word, row) ^ flip) not in (0, 7) for row, flip in zip(rows, polarities))
        assert any(legal(x) for x in range(64))
        expected = {t for t in range(64) if all(legal(x ^ t) for x in support)}
        computed = {t for t in range(64)
                    if all(((extract(t, row) ^ flip) & 3) in (1, 2)
                           for row, flip in zip(rows, polarities))}
        assert computed == expected
        assert bool(computed) == bool(negative)


if __name__ == "__main__":
    faces = strip_controls()
    native_bit_panels()
    checks = local_gauges()
    cycle_controls()
    print(f"{faces} signed-word faces, 21/32 surviving scalar masks on the five-site panel.")
    print(f"{checks} local gauge comparisons, two twisted native factors and two connected cycles.")
