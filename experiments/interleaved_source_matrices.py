"""Independent finite controls for order signs, Slater amplitudes and the native register."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, cos, log, pi, sin
from boundary_spin_word import determinant, padded_columns, pfaffian


def occupation_amplitudes(matrix):
    values = [0] * (1 << len(matrix))
    values[0] = 1
    for mask in range(1, len(values)):
        if mask.bit_count() % 2:
            continue
        first = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << first)
        sign = 1
        choices = rest
        while choices:
            low = choices & -choices
            j = low.bit_length() - 1
            values[mask] += sign * matrix[first][j] * values[rest ^ low]
            sign = -sign
            choices ^= low
    return values


def ordered_matrix(columns, order, redefine):
    pub = len(columns[0])
    result = [[0] * len(order) for _ in order]
    for i, u in enumerate(order):
        for j in range(i + 1, len(order)):
            v = order[j]
            if u < pub <= v:
                upper = columns[v - pub][u]
            elif v < pub <= u:
                upper = columns[u - pub][v] * (1 if redefine else -1)
            else:
                continue
            result[i][j], result[j][i] = upper, -upper
    return result


def direct_old_masses(columns, order, redefine):
    amplitudes = occupation_amplitudes(ordered_matrix(columns, order, redefine))
    for i in range(len(order)):
        step = 1 << i
        for base in range(0, len(amplitudes), 2 * step):
            for j in range(base, base + step):
                a, b = amplitudes[j], amplitudes[j + step]
                amplitudes[j], amplitudes[j + step] = a + b, a - b
    masses = [0] * 8
    old_positions = [order.index(i) for i in range(3)]
    for mask, value in enumerate(amplitudes):
        old = sum(((mask >> pos) & 1) << i for i, pos in enumerate(old_positions))
        masses[old] += value**2
    return masses


def trace_checks():
    columns = [[1, -2, 1], [-1, 1, 2], [2, 1, 0]]
    tests = 0
    for public_positions in combinations(range(6), 3):
        publics = iter(range(3))
        helpers = iter(range(3, 6))
        order = [next(publics) if i in public_positions else next(helpers) for i in range(6)]
        for redefine in (False, True):
            t = [[int(order.index(j + 3) < order.index(i)) for j in range(3)] for i in range(3)]
            a = [[columns[j][i] * (-1 if redefine and t[i][j] else 1) for j in range(3)] for i in range(3)]
            amplitudes = occupation_amplitudes(ordered_matrix(columns, order, redefine))

            def entry(rows, helpers):
                sites = [*rows, *(3 + j for j in helpers)]
                return amplitudes[sum(1 << order.index(site) for site in sites)]

            for k in range(4):
                subsets = list(combinations(range(3), k))
                for rows, helpers in product(subsets, repeat=2):
                    minor = determinant([[a[i][j] for j in helpers] for i in rows])
                    inversions = sum(t[i][j] for i in rows for j in helpers)
                    assert entry(rows, helpers) == (-1) ** (comb(k, 2) + inversions) * minor
                for left, right in product(subsets, repeat=2):
                    difference = set(left) ^ set(right)
                    signs = [(-1) ** sum(t[i][j] for i in difference) for j in range(3)]
                    gram = [[sum(a[i][j] * signs[j] * a[l][j] for j in range(3))
                             for l in right] for i in left]
                    assert sum(entry(left, j) * entry(right, j) for j in subsets) == determinant(gram)
                    tests += 1
    return tests


def slater_checks():
    checks = 0
    for n in range(1, 9):
        j = [[int(u < v) - int(v < u) for v in range(n)] for u in range(n)]
        for k in range(0, n + 1, 2):
            # Nonorthonormal integer columns test the homogeneous identity directly.
            v = [[((i + 3) * (c + 2) + c*c) % 7 - 3 + 4 * (i == c)
                  for c in range(k)] for i in range(n)]
            pulled = [[sum(v[i][c] * j[i][l] * v[l][d] for i in range(n) for l in range(n))
                       for d in range(k)] for c in range(k)]
            minors = [determinant([v[i] for i in subset]) for subset in combinations(range(n), k)]
            assert pfaffian(pulled) == sum(minors)
            if sum(value**2 for value in minors):
                flat_probability = Fraction(sum(minors)**2, 2**n * sum(value**2 for value in minors))
                angles = [(2*h-1)*pi/(2*n) for h in range(1, n//2 + 1)]
                upper = 0.5
                for angle in angles:
                    upper *= max(cos(angle)**2, sin(angle)**2)
                assert float(flat_probability) <= upper + 1e-12
            checks += 1
    return checks


def exact_rank(rows):
    pivots = {}
    for row in rows:
        v = [Fraction(value) for value in row]
        for pos in sorted(pivots):
            if v[pos]:
                a = v[pos]
                v = [x - a*y for x, y in zip(v, pivots[pos])]
        pos = next((j for j, value in enumerate(v) if value), None)
        if pos is not None:
            pivots[pos] = [value / v[pos] for value in v]
    return len(pivots)


def particle_hole_checks():
    n = 6
    checks = 0
    for helpers in (set(), {0, 3, 4}, {1, 2, 5}, set(range(n))):
        for add_public, add_helper in product((0, 1), repeat=2):
            k = [[0] * n for _ in range(n)]
            for a, b in combinations(range(n), 2):
                cross = (a in helpers) != (b in helpers)
                allowed = cross or (add_public if a not in helpers else add_helper)
                if allowed:
                    k[a][b] = (a+2)*(b+3) % 7 - 2
                    k[b][a] = -k[a][b]
            state = occupation_amplitudes(k)
            for j in sorted(helpers):
                transformed = [0] * len(state)
                for mask, value in enumerate(state):
                    transformed[mask ^ (1 << j)] = (-1) ** (mask & ((1 << j)-1)).bit_count() * value
                state = transformed
            frozen = []
            for creation in (False, True):
                images = []
                for j in range(n):
                    image = [0] * len(state)
                    for mask, value in enumerate(state):
                        if bool(mask & (1 << j)) != creation:
                            image[mask ^ (1 << j)] = (-1) ** (mask & ((1 << j)-1)).bit_count() * value
                    images.append(image)
                frozen.append(n - exact_rank(images))
            public = set(range(n)) - helpers
            rank_p = exact_rank([[k[i][j] for j in sorted(public)] for i in sorted(public)])
            rank_h = exact_rank([[k[i][j] for j in sorted(helpers)] for i in sorted(helpers)])
            assert frozen[0] >= len(public) - rank_p
            assert frozen[1] >= len(helpers) - rank_h
            if rank_p + rank_h == 0:
                assert {mask.bit_count() for mask, v in enumerate(state) if v} == {len(helpers)}
            checks += 1
    return checks


def padded_checks():
    cols = padded_columns((1, 1, 1))
    # Hundreds of inversions are unnecessary to see the distinction: a single
    # split guard with old sites inside already produces a different spin law.
    uncut = [0, 1, *range(7, 15), *range(2, 7)]
    split = [7, 0, 8, 1, 9, 3, 10, 4, 11, 2, 12, 5, 13, 6, 14]
    for redefine in (False, True):
        masses = direct_old_masses(cols, uncut, redefine)
        assert len(set(masses)) == 1
    transported = direct_old_masses(cols, split, False)
    redefined = direct_old_masses(cols, split, True)
    assert len(set(transported)) > 1 and len(set(redefined)) > 1
    assert [p * sum(redefined) for p in transported] != [p * sum(transported) for p in redefined]
    return [Fraction(m[0] + m[-1], sum(m)) for m in (transported, redefined)]


if __name__ == "__main__":
    print(f"Checked {trace_checks()} signed Gram minors over all 20 interleavings in both conventions.")
    print(f"Checked {slater_checks()} integer Pfaffian pullbacks and normalized Slater word bounds.")
    print(f"Verified frozen filled/empty orbital dimensions on {particle_hole_checks()} interleaved skew matrices.")
    probabilities = padded_checks()
    print("One split block has monochromatic probabilities", *probabilities, "under the two conventions.")
    binary_entropy = lambda x: -x * log(x) - (1 - x) * log(1 - x)
    assert log(4 / 3) / 6 - binary_entropy(1 / 768) > 0.037
