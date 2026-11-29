"""Independent finite tests of class ranks, shortened bounds and printed colorings."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native, literal_masks, loss
from full_support_on_regular_column_directions import (
    construct, direction_classes, echelon, products, syndrome,
)
from projective_character_isolation import integer_det
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def dual_lines(dimension, prime):
    for pivot in range(dimension):
        for tail in product(range(prime), repeat=dimension-pivot-1):
            yield (0,)*pivot + (1,) + tail


def incidence(vertices, edges):
    return [tuple(int(i == v) - int(i == u) for i in range(1, vertices)) for u, v in edges]


def cycle_columns(vertices, edges, prime):
    edge_incidence = incidence(vertices, edges)
    reduced, pivots = echelon(zip(*edge_incidence), len(edges), prime)
    basis = []
    for f in range(len(edges)):
        if f not in pivots:
            vector = [0] * len(edges)
            vector[f] = 1
            for row, j in zip(reduced, pivots):
                vector[j] = -row[f] % prime
            basis.append(vector)
    return [tuple(row[i] for row in basis) for i in range(len(edges))]


def support(columns, form, prime):
    return tuple(i for i, col in enumerate(columns) if sum(a*b for a, b in zip(col, form)) % prime)


def regular_controls(rng):
    special = [tuple(int(i in ((j-1) % 5, (j+1) % 5)) - int(i == j)
                     for i in range(5)) for j in range(5)]
    minors = 0
    for size in range(1, 6):
        for rows, cols in product(combinations(range(5), size), repeat=2):
            assert abs(integer_det([[special[j][i] for j in cols] for i in rows])) <= 1
            minors += 1
    r10 = [tuple(int(i == j) for i in range(5)) for j in range(5)] + special
    edges = list(combinations(range(4), 2))
    nonplanar = list(product(range(3), range(3, 6)))
    ranks = isolations = 0
    for prime in (3, 5, 7):
        matrices = [incidence(4, edges), cycle_columns(4, edges, prime), r10,
                    incidence(6, nonplanar), cycle_columns(6, nonplanar, prime)]
        for matrix in matrices:
            r = len(matrix[0])
            cols = tuple(direction_classes(matrix, prime))
            masks = {sum(1 << i for i in support(cols, a, prime)) for a in dual_lines(r, prime)}
            cocircuits = [mask for mask in masks if not any(x != mask and x & mask == x for x in masks)]
            for i in range(len(cols)):
                assert any(x & y == 1 << i for x in cocircuits for y in cocircuits)
                isolations += 1
            # Invertible row shears, independent projective rescaling, copies, loops and permutations.
            copy = []
            for c in matrix:
                transformed = [(c[i] + (2*c[i-1] if i else 0)) % prime for i in range(r)]
                for _ in range(rng.randint(1, 4)):
                    scalar = rng.randrange(1, prime)
                    copy.append(tuple(v*scalar % prime for v in transformed))
            copy.extend([(0,)*r]*2)
            rng.shuffle(copy)
            for b in (matrix, copy):
                for power in (2, 3, 4):
                    assert len(products(b, r, power, prime)) == len(cols)
                    ranks += 1
    return minors, isolations, ranks


def shortened_dimension(basis, zeros, prime):
    _, pivots = echelon(([row[i] for i in zeros] for row in basis), len(zeros), prime)
    return len(basis) - len(pivots)


def bound_controls(columns, r, prime):
    groups = direction_classes(columns, prime)
    square, cube = (products(columns, r, power, prime) for power in (2, 3))
    defect = len(groups) - len(square)
    delta = len(cube) - len(square)
    repeated = [v for v, items in groups.items() if len(items) >= 2]
    h = r - len(echelon(repeated, r, prime)[1])
    assert 0 <= delta <= defect
    quantum = classical = Fraction(0)
    d = len(columns) + 1
    count = 0
    for form in dual_lines(r, prime):
        active = set(support(columns, form, prime))
        w = len(active)
        assert w > 0
        zeros = [i for i in range(len(columns)) if i not in active]
        local2, local3 = (shortened_dimension(space, zeros, prime) for space in (square, cube))
        dirs = sum(bool(active.intersection(i for i, _ in items)) for items in groups.values())
        assert dirs-defect <= local2 <= dirs and 0 <= local3-local2 <= delta
        if defect == 0:
            assert local2 == local3 == dirs
        quantum += 2 * prime**r * (prime-1) * Fraction(prime**local2, (prime-1)**w)
        classical += Fraction(prime**local3, prime**w)
        d = min(d, w)
        count += 1
    factor = Fraction(prime**delta, 2*(prime-1)*prime**r) * Fraction(prime-1, prime)**d
    assert classical <= quantum * factor
    lower = 2 * Fraction(prime**r, prime**defect) * (prime**h-1) * Fraction(prime, prime-1)**d
    assert quantum >= lower
    if h:
        singles = sum(len(items) == 1 for items in groups.values())
        assert singles >= sum((d+prime**i-1)//prime**i for i in range(h))
    return quantum, classical, d, count


def arbitrary_controls(rng):
    tests = projections = words = 0
    infeasible = 0
    for prime in (3, 5):
        for r in range(1, 4):
            eye = [tuple(int(i == j) for i in range(r)) for j in range(r)]
            for _ in range(12):
                columns = eye + [tuple(rng.randrange(prime) for _ in range(r))
                                 for _ in range(rng.randint(1, 4))]
                if rng.randrange(2):
                    columns.append(tuple(2*v % prime for v in columns[0]))
                forbidden = [rng.randrange(prime) for _ in columns]
                origin = syndrome(columns, forbidden, r, prime)
                attainable = set()
                for letters in product(range(1, prime), repeat=len(columns)):
                    # Enumerate literal non-forbidden words independently of class aggregation.
                    y = [(a+b) % prime for a, b in zip(letters, forbidden)]
                    attainable.add(tuple(sum(y[j]*columns[j][i] for j in range(len(y))) % prime
                                         for i in range(r)))
                    words += 1
                for target in product(range(prime), repeat=r):
                    y = construct(columns, target, forbidden, prime)
                    assert (y is not None) == (target in attainable)
                    if y is not None:
                        assert all(a != b for a, b in zip(y, forbidden))
                        assert syndrome(columns, y, r, prime) == target
                    else:
                        infeasible += 1
                    tests += 1
                assert all(0 <= a < prime for a in origin)
                projections += bound_controls(columns, r, prime)[-1]
    assert infeasible
    return words, tests, infeasible, projections


def graph_checks():
    original = list(combinations(range(4), 2))
    checks = full = native = 0
    for lengths in ((1,)*6, (2,1,1,1,1,1), (2,)*6, (10,)*6):
        edges = []
        vertices = 4
        for (u, v), length in zip(original, lengths):
            path = [u] + list(range(vertices, vertices+length-1)) + [v]
            vertices += length-1
            edges.extend(zip(path, path[1:]))
        cols = cycle_columns(vertices, edges, 3)
        r = len(cols[0])
        quantum, _, d, _ = bound_controls(cols, r, 3)
        assert d == min(sum(lengths[j] for j, edge in enumerate(original) if set(edge) <= set(tri))
                        for tri in combinations(range(4), 3))
        if min(lengths) == 10:
            assert 2**d >= 3**(2*r + 6 + 2) and quantum < Fraction(1, 2)
        for target in product(range(3), repeat=r):
            y = construct(cols, target, [0]*len(edges), 3)
            if target == (0,)*r:
                assert (y is not None) == (max(lengths) > 1)
            if y is not None:
                assert all(y) and syndrome(cols, y, r, 3) == target
            checks += 1
        word = construct(cols, (0,)*r, [0]*len(edges), 3)
        if word is None:
            assert all(len(set(color)) < 4 for color in product(range(3), repeat=4))
            continue
        neighbors = [[] for _ in range(vertices)]
        for (u, v), value in zip(edges, word):
            neighbors[u].append((v, value))
            neighbors[v].append((u, -value))
        colors = {0: 0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v, diff in neighbors[u]:
                value = (colors[u]+diff) % 3
                if v not in colors:
                    stack.append(v)
                    colors[v] = value
                assert colors[v] == value and value != colors[u]
        bits = sum(1 << (3*i+c) for i, c in colors.items())
        pad = 3*vertices+1
        clauses = [(3*i+1, 3*i+2, 3*i+3) for i in range(vertices)]
        pairs = [(3*i+c+1, 3*i+k+1) for i in range(vertices) for c, k in combinations(range(3), 2)]
        pairs.extend((3*u+c+1, 3*v+c+1) for u, v in edges for c in range(3))
        clauses.extend((-a, -b, sign*pad) for a, b in pairs for sign in (1, -1))
        assert loss(literal_masks(clauses), bits) == 0
        for decorated, anchor in product((False, True), range(2)):
            _, last, blocks = print_native(clauses, decorated)
            masks = literal_masks([row for block in blocks for row in block])
            lift = lift_word(clauses, bits, decorated, anchor, False)
            assert lift.bit_length() <= last and loss(masks, lift) == 0
            native += len(masks)
            full += 1
    return checks, full, native


def contrasting_matrices(rng):
    # This irregular control separates the two coarse distance tests.
    prime = 101
    roots = [t for t in range(prime) if pow(t, 10, prime) == 1]
    points = roots + [t for t in range(prime) if t not in roots][:21]
    cols = [tuple(pow(t, n, prime) for n in (0,1,4,10)) for t in points]
    assert len(roots) == 10 and len(set(points)) == 31
    s2, s3 = [len(products(cols, 4, j, prime)) for j in (2, 3)]
    assert (s2, s3) == (10, 19)
    assert len(support(cols, (-1,0,0,1), prime)) == 21
    assert 100**21 >= 101**(2*4+s2+2) and 21 < 4+s3
    # A growing, hidden graphic control satisfies the coarse quantum criterion.
    r = 20
    copies = 2*(r+1)
    large = []
    for v in incidence(r+1, combinations(range(r+1), 2)):
        for _ in range(copies):
            scale = rng.choice((1, 2))
            large.append(tuple(scale*x % 3 for x in v))
    rng.shuffle(large)
    d = copies*r
    assert 2**d >= 3**(2*r+r*(r+1)//2+2)
    for _ in range(3):
        forbidden = [rng.randrange(3) for _ in large]
        target = tuple(rng.randrange(3) for _ in range(r))
        y = construct(large, target, forbidden, 3)
        assert all(x != b for x,b in zip(y, forbidden)) and syndrome(large, y, r, 3) == target
    # A simple nonregular ternary line misses precisely the zero syndrome.
    cols = [(1,0), (0,1), (1,1), (1,2)]
    assert [len(products(cols, 2, j, 3)) for j in (2,3)] == [3,4]
    assert all((construct(cols, b, (0,)*4, 3) is not None) == any(b)
               for b in product(range(3), repeat=2))
    # The fine quantum bound certifies this regular triangle although the distance test misses.
    cols = [(1,0)]*5 + [(0,1)]*7 + [(1,1)]*9
    fine, _, d, _ = bound_controls(cols, 2, 3)
    assert fine < Fraction(1, 2) and 2**d < 3**(2*2+3+2)
    return len(large), fine


if __name__ == "__main__":
    rng = Random(735109)
    print("Integer minors, singleton cocircuit intersections, product ranks:", regular_controls(rng))
    print("Independent words, exact syndrome decisions, infeasible, shortened comparisons:",
          arbitrary_controls(rng))
    print("Graph syndromes, complete lifts, literal native rows:", graph_checks())
    print("Growing physical columns and exact fine-only failure bound:", contrasting_matrices(rng))
