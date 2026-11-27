"""Exact controls for two-copy switch tests, extensions, and support decoding."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from random import Random

from high_girth_near_parity_moments import cubic_cover, entry_oracle


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def difference(points, edge):
    u, v, sign = edge
    return tuple(x - sign * y for x, y in zip(points[u], points[v]))


def pair_tests(n, poles):
    tests = [((i - 1, i, 1), (i - 1, i, -1)) for i in range(1, n)]
    for left, right in poles:
        tests.extend(product(left, right))
    return tests


def echelon(rows, width):
    pivots = {}
    for original in rows:
        row = list(map(Fraction, original))
        for j in range(width):
            if not row[j]:
                continue
            if j in pivots:
                multiple = row[j]
                row = [x - multiple * y for x, y in zip(row, pivots[j])]
            else:
                scale = row[j]
                pivots[j] = [x / scale for x in row]
                break
    return pivots


def kernel_dimension(points, tests, order):
    """Symmetric tensors in a specified support, in a monomial basis."""
    r = len(points[0])
    table = list(combinations_with_replacement(range(r), order))
    column = {indices: j for j, indices in enumerate(table)}
    width = len(table)

    def equations():
        for e, h in tests:
            a, b = difference(points, e), difference(points, h)
            for tail in combinations_with_replacement(range(r), order - 2):
                row = [0] * width
                for i, j in product(range(r), repeat=2):
                    row[column[tuple(sorted((i, j) + tail))]] += a[i] * b[j]
                yield row

    return width - len(echelon(equations(), width))


def candidates(points):
    r = len(points[0])
    basis = next(b for b in combinations(range(len(points)), r)
                 if len(echelon([points[j] for j in b], r)) == r)
    for tail in product((-1, 1), repeat=r - 1):
        values = (1,) + tail
        aug = [tuple(points[j]) + (v,) for j, v in zip(basis, values)]
        eq = echelon(aug, r)
        coef = [Fraction(0)] * r
        for i in reversed(range(r)):
            coef[i] = eq[i][-1] - dot(eq[i][i + 1:r], coef[i + 1:])
        word = tuple(dot(p, coef) for p in points)
        if all(abs(x) == 1 for x in word):
            yield word


def accepted(word, poles):
    def agrees(edge):
        i, j, sign = edge
        return word[i] == sign * word[j]

    return all(all(map(agrees, left)) or all(map(agrees, right))
               for left, right in poles)


def sharp_example():
    points = [(2, 1), (2, -1), (-1, 2), (-1, -2)]
    poles = [([(0, 1, 1), (2, 3, 1)], [(0, 1, -1), (2, 3, -1)]),
             ([(1, 2, 1), (3, 0, -1)], [(1, 2, -1), (3, 0, 1)])]
    tests = pair_tests(4, poles)
    assert all(dot(difference(points, e), difference(points, h)) == 0
               for e, h in tests)
    assert not any(accepted(w, poles) for w in product((-1, 1), repeat=4))
    gram = [[dot(p, q) for q in points] for p in points]
    assert [dot(row, row) for row in gram] == [50] * 4
    assert len(echelon(gram, 4)) == 2
    assert kernel_dimension(points, tests, 2) == 1
    assert kernel_dimension(points, tests, 3) == 0
    return len(tests)


def support_controls():
    rng = Random(270115)
    totals = {True: 0, False: 0}
    for r in (1, 2, 3):
        for _ in range(32):
            n = r + 3
            points = list(product((-1, 1), repeat=r))
            points = [points[0]] + [tuple(1 if i == j else -1 for j in range(r))
                                    for i in range(r - 1)] + rng.choices(points, k=n - r)
            assert len(echelon(points, r)) == r
            poles = []
            for _ in range(3):
                pair = []
                for _ in range(2):
                    pole = []
                    for _ in range(rng.randrange(1, 4)):
                        i, j = rng.sample(range(n), 2)
                        pole.append((i, j, rng.choice((-1, 1))))
                    pair.append(pole)
                poles.append(pair)
            solutions = sum(accepted(w, poles) for w in candidates(points))
            dim = kernel_dimension(points, pair_tests(n, poles), r + 1)
            assert dim == solutions
            totals[bool(solutions)] += 1
    assert all(totals.values())
    return totals


def moment_controls():
    # This separate signed-switch control enforces XOR at both switch settings.
    # Its parity obstruction follows by multiplying all 108 ternary equations.
    rows, n, girth = cubic_cover()
    assert n == 162 and girth == 18
    signs = [-1] + [1] * (len(rows) - 1)
    mask_left = sum(1 << j for j in (*range(27), *range(135, 162)))
    right = [j for j in range(n) if not (1 << j) & mask_left]
    poles = {}
    for row, sign in zip(rows, signs):
        selector = row & mask_left
        assert selector.bit_count() == 1
        edges = [j for j in right if (1 << j) & row]
        assert len(edges) == 2
        poles.setdefault(selector, []).append((row ^ selector, sign))
    assert all(len(items) == 2 for items in poles.values())
    assert all(sum((row >> j) & 1 for row in rows) == 2 for j in range(n))

    def moment(indices):
        mask = 0
        for i in indices:
            mask ^= 1 << i
        return entry_oracle(rows, signs, mask, 4)

    feature = lambda edge_mask: [j for j in right if (1 << j) & edge_mask]
    comparisons = 0
    for items in poles.values():
        for (edge, s), (other, minus_t) in product(items, repeat=2):
            t = -minus_t
            coords, other_coords = feature(edge), feature(other)
            energy = 1 - s * moment(coords) - t * moment(other_coords)
            energy += s * t * moment(coords + other_coords)
            assert energy == 0
            d1 = dict(zip(coords, (1, -s)))
            d2 = dict(zip(other_coords, (1, -t)))
            assert sum(w * d2.get(i, 0) for i, w in d1.items()) == 0
            comparisons += 1

    # Unnormalized matrix entries, with denominator N^2 implicit.
    for i, j in product(right, repeat=2):
        assert moment([i, j, i, j]) == 1
    rng = Random(8107)
    for _ in range(400):
        i, j, k, h = rng.choices(right, k=4)
        assert moment([i, j, k, h]) == moment([k, j, i, h])
        assert sum(moment([i, a, k, a]) for a in right) == len(right) * moment([i, k])

    # All possible nontrivial rows relating two distinct right-pair features.
    # A nonempty boundary of size at most four uses at most two source rows.
    # Two left-endpoints cancel exactly for the two rows of one selector.
    gram_edges = {}
    for items in poles.values():
        (u, s), (v, t) = items
        four = feature(u ^ v)
        assert len(four) == 4 and moment(four) == s * t
        for a in combinations(four, 2):
            b = tuple(i for i in four if i not in a)
            if a < b:
                # The nontrivial Gram blocks have size two in this control.
                assert a not in gram_edges and b not in gram_edges
                gram_edges[a] = (b, s * t)
                gram_edges[b] = (a, s * t)
    return len(poles), comparisons, len(right) ** 2, len(gram_edges) // 2


def perfect_matchings(sites):
    if not sites:
        yield ()
        return
    i, *tail = sites
    for j in tail:
        for rest in perfect_matchings([k for k in tail if k != j]):
            yield ((i, j),) + rest


def matching_cut_controls():
    count = 0
    for n in range(2, 9):
        vertices = tuple(range(n))
        if n % 2:
            matchings = [matching for i in vertices for matching in
                         perfect_matchings([j for j in vertices if j != i])]
        else:
            matchings = list(perfect_matchings(vertices))
        for size in range(1, n // 2 + 1):
            for chosen in combinations(vertices, size):
                cut = set(chosen)
                missed = [0] * n
                for matching in matchings:
                    cross = {v for i, j in matching if (i in cut) != (j in cut)
                             for v in (i, j)}
                    for i in vertices:
                        missed[i] += i not in cross
                denominator = n if n % 2 else n - 1
                for i in vertices:
                    opposite = n - size if i in cut else size
                    assert missed[i] * denominator == len(matchings) * (denominator - opposite)
                    count += 1
    return count


def tree_word(n, transcript):
    word = {0: 1}
    for _ in range(n):
        for i, j, sign in transcript:
            if i in word and j not in word:
                word[j] = sign * word[i]
            elif j in word and i not in word:
                word[i] = sign * word[j]
    return tuple(word[i] for i in range(n)) if len(word) == n else None


def measurement_control(vectors, exact):
    n, steps = 4, 3
    t = steps + 2
    coefficients = (1, 2)
    options = [(i, j, sign) for matching in perfect_matchings(list(range(n)))
               for i, j in matching for sign in (-1, 1)]
    full_norm = sum(c * d * dot(x, y) ** t
                    for c, x in zip(coefficients, vectors) for d, y in zip(coefficients, vectors))
    normalization = 6 ** steps * full_norm  # 3 matchings and a normalized ± bra at each step
    poles = [([(0, 1, 1)], [(0, 1, 1)]), ([(1, 2, 1)], [(1, 2, 1)])]
    total = connected = energy_twice = positive = 0
    for transcript in product(options, repeat=steps):
        amplitudes = list(coefficients)
        for i, j, sign in transcript:
            for a, vec in enumerate(vectors):
                amplitudes[a] *= vec[i] + sign * vec[j]
        residual = [[sum(c * vec[i] * vec[j] for c, vec in zip(amplitudes, vectors))
                     for j in range(n)] for i in range(n)]
        mass = sum(dot(row, row) for row in residual)
        if not mass:
            continue
        positive += 1
        total += mass
        readback = sum(sum((a - sign * b) ** 2 for a, b in zip(residual[i], residual[j]))
                       for i, j, sign in transcript)
        energy_twice += readback
        word = tree_word(n, transcript)
        if word:
            connected += mass
            overlap = sum(word[i] * word[j] * residual[i][j] for i, j in product(range(n), repeat=2))
            assert n ** 2 * mass - overlap ** 2 <= 2 * n ** 4 * readback
            if exact:
                assert accepted(word, poles) and overlap ** 2 == n ** 2 * mass
    assert total == normalization
    # Each ordered pair of opposite read results gives delta_ij/4. A fixed
    # edge occurs in one of three matchings, so E[2E] = steps * sum(delta)/3.
    delta_sum = 0
    for i, j in combinations(range(n), 2):
        delta_sum += sum(c * d * (x[i] ** 2 - x[j] ** 2) * (y[i] ** 2 - y[j] ** 2) *
                         dot(x, y) ** (t - 2)
                         for c, x in zip(coefficients, vectors) for d, y in zip(coefficients, vectors))
    assert Fraction(energy_twice, normalization) == Fraction(steps * delta_sum, 3 * full_norm)
    assert (energy_twice == 0) == exact
    return positive, Fraction(connected, normalization)


if __name__ == "__main__":
    print("rank-two negative cycle, zero-energy tests:", sharp_example())
    print("support/extension controls (solvable, impossible):", support_controls())
    print("XOR switches, zero tests, uniform diagonal entries, signed Gram pairs:",
          moment_controls())
    print("odd/even coordinate cut probabilities:", matching_cut_controls())
    print("exact entangled readout (positive transcripts, connected mass):",
          measurement_control([(1, 1, 1, 1), (1, 1, 1, -1)], True))
    print("positive-energy readout (positive transcripts, connected mass):",
          measurement_control([(1, 1, 1, 2), (1, 2, 1, 1)], False))
