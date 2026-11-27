"""Finite exact controls for sector rounding and gauges of the native NAE compiler."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def sympl(a, b):
    return (((a & 3) & (b >> 2)) ^ ((b & 3) & (a >> 2))).bit_count() % 2


def shear(a, b):
    return tuple(v ^ (sympl(a, v) * b) ^ (sympl(b, v) * a) for v in range(16))


def anf_degree(values):
    q0, q1, q2, q3 = values
    return 2 if q0 ^ q1 ^ q2 ^ q3 else int(len(set(values)) > 1)


CONTEXTS = ((1, 2), (8, 4), (9, 6), (1, 8), (2, 4), (3, 12))


def native_helpers(old, context, forbidden):
    d1, d2, d3 = old
    truth_tables = [[] for _ in range(7)]
    parity = int(context == 5)
    checks = 0
    for p, q in product((0, 1), repeat=2):
        z1, z2, z3 = (value ^ f for value, f in zip((p, q, p ^ q ^ parity), forbidden))
        h1 = int(not (d1 or d2))
        h2 = h1 & (1 ^ d3)
        h3 = h2 & (1 ^ z1)
        ternaries = ((d1, d2, h1), (1 ^ h1, d3, h2), (1 ^ h2, z1, h3),
                     (1 ^ h3, z2, z3))
        helpers = []
        for a, b, c in ternaries:
            s = int(not (a or b))
            helpers.append(s)
            assert len({a, b, s}) > 1 and len({1 ^ s, c, 0}) > 1
            checks += 2
        for table, value in zip(truth_tables, (h1, h2, h3, *helpers)):
            table.append(value)
    return tuple(map(anf_degree, truth_tables)), checks


def square_control():
    gens = [shear(a, b) for a, b in CONTEXTS]
    ident = tuple(range(16))
    group, frontier = {ident}, {ident}
    while frontier:
        frontier = {tuple(h[v] for v in z) for h in gens for z in frontier} - group
        group |= frontier
    planes = {frozenset((a, b, a ^ b)) for a, b in combinations(range(1, 16), 2)
              if not sympl(a, b)}
    histogram = Counter()
    for plane in planes:
        intersections = [plane & {s[x] for x in plane} for s in gens]
        ranks = tuple(2 - ((1 + len(z)).bit_length() - 1) for z in intersections)
        histogram[tuple(ranks.count(i) for i in (0, 1, 2))] += 1
        for z in intersections:
            assert len(z) in (0, 1, 3)
    assert histogram == {(4, 0, 2): 6, (2, 0, 4): 9} and len(group) == 36
    checks = 0
    for old in product((0, 1), repeat=3):
        for context in range(6):
            for forbidden in product((0, 1), repeat=3):
                if sum(forbidden) % 2 == int(context == 5):
                    continue
                degrees, count = native_helpers(old, context, forbidden)
                checks += count
                assert max(degrees[:-1]) <= 1
                assert (degrees[-1] == 2) == (not any(old))
    return len(group), sorted(histogram.items()), checks


SIGN_ROWS = ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1))


def sector_control():
    tested = 0
    for counts in product(range(6), repeat=4):
        if not sum(counts):
            continue
        triple = tuple(tuple(sum(c * v[i] * v[j] for c, v in zip(counts, SIGN_ROWS))
                             for j in range(3)) for i in range(3))
        a, b, c = triple
        det = (a[0] * (b[1] * c[2] - b[2] * c[1])
               - a[1] * (b[0] * c[2] - b[2] * c[0])
               + a[2] * (b[0] * c[1] - b[1] * c[0]))
        pairs = [triple[i][j] for i, j in combinations(range(3), 2)]
        zero_pairs = pairs.count(0)
        if det and zero_pairs < 2:
            continue
        mass = sum(counts)
        agreements = [Fraction(mass + p, 2 * mass) for p in pairs]
        fail = Fraction(counts[0], mass)
        if det == 0:
            assert sum(c != 0 for c in counts) <= 2 and min(agreements) == fail
        assert min(agreements) <= 2 * fail
        tested += 1
    return tested


def matrix_product(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


def pauli(v):
    """Real representative up to overall phase: X^a Z^b."""
    return tuple(tuple(int(i == (j ^ (v & 3))) * (-1) ** ((j & (v >> 2)).bit_count())
                       for j in range(4)) for i in range(4))


def reflection_control():
    identity = pauli(0)
    checks = 0
    for a, b in CONTEXTS:
        for sign1, sign2 in product((-1, 1), repeat=2):
            pa, pb = pauli(a), pauli(b)
            pairs = [tuple(tuple(identity[i][j] + sign * matrix[i][j] for j in range(4))
                           for i in range(4)) for sign, matrix in ((sign1, pa), (sign2, pb))]
            p4 = matrix_product(*pairs)
            reflection2 = tuple(tuple(2 * identity[i][j] - p4[i][j] for j in range(4))
                                for i in range(4))
            assert sum(p4[i][i] for i in range(4)) == 4
            for v, predicted in enumerate(shear(a, b)):
                image4 = matrix_product(matrix_product(reflection2, pauli(v)), reflection2)
                flat = tuple(x for row in image4 for x in row)
                target = tuple(4 * x for row in pauli(predicted) for x in row)
                assert flat in (target, tuple(-x for x in target))
                checks += 1
    return checks


def flag_control():
    generators = [shear(a, b) for a, b in CONTEXTS]
    passed = 0
    for mask in range(1 << len(generators)):
        chosen = [s for i, s in enumerate(generators) if (mask >> i) & 1]
        group = frontier = {tuple(range(16))}
        while frontier:
            frontier = {tuple(h[v] for v in z) for h in chosen for z in frontier} - group
            group = group | frontier
        flag = {0}
        while len(flag) < 4:
            candidate = next((v for v in range(1, 16) if v not in flag
                              and all(not sympl(v, u) for u in flag)
                              and all((s[v] ^ v) in flag for s in chosen)), None)
            if candidate is None:
                break
            flag |= {v ^ candidate for v in flag}
        assert (len(flag) == 4) == (len(group) & (len(group) - 1) == 0)
        passed += len(flag) == 4
    return 64, passed


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3]
                 for i in range(3))


def kernel_control():
    """Independent exact intersection search on rotated real rank-three NAE models."""
    normals = [(1, 0, 0), (1, 2, 3), (1, 0, 3), (1, 2, 0),
               (2, 3, 1), (3, 4, 2), (1, 1, 1), (0, 1, 2)]
    # In a reflected orthogonal basis, the three sign classes each have one minus.
    # The pair kernel is the plane perpendicular to the third basis vector.
    rows = [tuple(tuple(dot(u, u) * int(i == j) - 2 * u[i] * u[j]
                        for j in range(3)) for i in range(3)) for u in normals]
    for row in rows:
        assert all(dot(x, y) == 0 for x, y in combinations(row, 2))
    pool = [v for row in rows for v in row]
    lines = [c for x, y in combinations(pool, 2) if any(c := cross(x, y))]

    def contains(constraints, v):
        if not constraints:
            return False
        if len(constraints) == 1:
            return not any(cross(constraints[0], v))
        return dot(cross(*constraints), v) == 0

    def search(clauses, constraints=()):
        row = next((c for c in clauses if not any(contains(constraints, v) for v in c)), None)
        if row is None:
            return True
        if len(constraints) == 2:
            return False
        return any(search(clauses, (*constraints, v)) for v in row)

    positive = 0
    for mask in range(1 << len(rows)):
        clauses = [row for i, row in enumerate(rows) if (mask >> i) & 1]
        expected = any(all(any(dot(line, v) == 0 for v in c) for c in clauses)
                       for line in lines)
        assert search(clauses) == expected
        positive += expected
    assert 1 < positive < 255
    return 256, positive


def leakage_control():
    for denominator in range(3, 101):
        s = Fraction(1, denominator)
        # u1,u2 have opposite x components and equal y,z. Work with squares.
        x2, y2, z2 = 1 - s, s * (1 - s), s * s
        assert x2 + y2 + z2 == 1
        c12 = y2 + z2 - x2
        assert 1 + c12 - 2 * s == 0
        assert min((1 + c12) / 2, (1 - s) / 2) == s
        assert 2 * z2 == 2 * s * s
    return 98


if __name__ == "__main__":
    print("Square subgroup, gauges by support rank, native eigenword tests:", square_control())
    print("Physical Clifford conjugations:", reflection_control())
    print("Square subgroups generated by subsets, flag successes:", flag_control())
    print("Two-dimensional or split-sector loss distributions:", sector_control())
    print("Rotated-context families, common-seed successes:", kernel_control())
    print("Split-sector leakage examples:", leakage_control())
