"""Eliminate orientation tables, ternary flats, and binary observable relations."""
from itertools import combinations, product
from random import Random

ALPHABET = tuple(product(range(2), range(3)))


def affine_space(rows, width, prime):
    """Particular solution and nullspace for augmented rows over a prime field."""
    pivots = {}
    for raw in rows:
        row = [v % prime for v in raw]
        for j in sorted(pivots):
            if row[j]:
                coefficient = row[j]
                row = [(v - coefficient * b) % prime for v, b in zip(row, pivots[j])]
        j = next((k for k in range(width) if row[k]), None)
        if j is None:
            if row[-1]:
                return None
            continue
        scale = pow(row[j], -1, prime)
        row = [(scale * v) % prime for v in row]
        for k in pivots:
            if pivots[k][j]:
                coefficient = pivots[k][j]
                pivots[k] = [(v - coefficient * b) % prime for v, b in zip(pivots[k], row)]
        pivots[j] = row
    base = [0] * width
    for j, row in pivots.items():
        base[j] = row[-1]
    directions = []
    for free in sorted(set(range(width)) - set(pivots)):
        direction = [int(j == free) for j in range(width)]
        for j, row in pivots.items():
            direction[j] = -row[free] % prime
        directions.append(direction)
    return base, directions


def hull_equations(points, prime):
    points = iter(points)
    first = next(points)
    differences = ([a - b for a, b in zip(point, first)] + [0] for point in points)
    _, equations = affine_space(differences, len(first), prime)
    return [row + [sum(a*b for a, b in zip(row, first)) % prime] for row in equations]


def embed(row, indices, width):
    out = [0] * width + [row[-1]]
    for j, coefficient in zip(indices, row[:-1]):
        out[j] = coefficient
    return out


def enumerate_space(space, prime):
    base, directions = space
    for values in product(range(prime), repeat=len(directions)):
        yield tuple((v + sum(a*b[j] for a, b in zip(values, directions))) % prime
                    for j, v in enumerate(base))


def digit_map(space):
    """Bit forms stored as masks; bit zero is the constant."""
    base, directions = space
    lines = {}
    output = []
    for j, offset in enumerate(base):
        column = [row[j] for row in directions]
        scale = next((a for a in column if a), 0)
        if not scale:
            output.extend(int(offset == target) for target in range(2))
            continue
        line = tuple((a * scale) % 3 for a in column)  # each nonzero trit is its own inverse
        index = lines.setdefault(line, len(lines))
        first, second = 1 << (1 + 2*index), 1 << (2 + 2*index)
        for target in range(2):
            canonical = (scale * (target-offset)) % 3
            output.append((first, second, 1 ^ first ^ second)[canonical])
    return lines, output


def table(scope, predicate):
    return tuple(scope), tuple(w for w in product(ALPHABET, repeat=len(scope)) if predicate(w))


def print_grid(side, rng):
    n = side**2
    length = 8
    size = n * length
    signs, trits = [], [rng.randrange(3) for _ in range(size)]
    phases = []
    for _ in range(n):
        local = [rng.randrange(2) for _ in range(length-1)]
        local.append(sum(local) % 2)
        signs.extend(local)
        phase = 1
        for bit in local:
            phases.append(phase)
            phase *= (-1)**bit
        assert phase == 1
    tables = []
    for j in range(size):
        triple = tuple((j+k) % size for k in range(3))
        rhs = sum(signs[k] for k in triple) % 2
        tables.append(table(triple, lambda w: sum(s for s, _ in w) % 2 == rhs))
    for i in range(n):
        for j in range(length):
            triple = tuple(i*length+(j+k) % length for k in range(3))
            def translation(w):
                (s, a), (r, b), (_, c) = w
                return (a + (-1)**s * b + (-1)**(s+r) * c) % 3
            rhs = translation(tuple((signs[k], trits[k]) for k in triple))
            tables.append(table(triple, lambda w: translation(w) == rhs))
    orders = (list(range(n)), [r*side+c for c in range(side) for r in range(side)])
    digit_scopes = []
    for digit, order in enumerate(orders):
        for start in range(n):
            clouds = [order[(start+k) % n] for k in range(3)]
            triple = tuple(i*length+3*digit+k for k, i in enumerate(clouds))
            targets = [(trits[j] + phases[j]*(digit-trits[i*length])) % 3
                       for i, j in zip(clouds, triple)]
            rhs = sum(trits[i*length] == digit for i in clouds) % 2
            tables.append(table(triple, lambda w: sum(x == a for (_, x), a in zip(w, targets)) % 2 == rhs))
            digit_scopes.extend(triple)
    for _, allowed in tables:
        for j, k in combinations(range(3), 2):
            assert len({(w[j], w[k]) for w in allowed}) == len(ALPHABET)**2
    assert len(digit_scopes) == len(set(digit_scopes))
    return size, tables, tuple(zip(signs, trits))


def solve_grid(size, tables):
    orientations = []
    for scope, allowed in tables:
        equations = hull_equations(set(tuple(s for s, _ in w) for w in allowed), 2)
        orientations.extend(embed(row, scope, size) for row in equations)
    signs, directions = affine_space(orientations, size, 2)
    assert not directions
    ternary, binary = [], []
    for scope, allowed in tables:
        rows = [tuple(a for _, a in w) for w in allowed if all(s == signs[j] for j, (s, _) in zip(scope, w))]
        for equation in hull_equations(rows, 3):
            ternary.append(embed(equation, scope, size))
        indices = [2*j+k for j in scope for k in range(2)]
        digit_vectors = [tuple(int(a == k) for a in row for k in range(2)) for row in rows]
        for equation in hull_equations(digit_vectors, 2):
            binary.append((indices, equation))
    space = affine_space(ternary, size, 3)
    lines, forms = digit_map(space)
    width = 2*len(lines)
    checks = []
    for indices, row in binary:
        form = row[-1]
        for j, coefficient in zip(indices, row[:-1]):
            if coefficient:
                form ^= forms[j]
        checks.append([(form >> (i+1)) & 1 for i in range(width)] + [form & 1])
    digits, directions = affine_space(checks, width, 2)
    assert not directions
    dictionary = 1 + sum(a << (i+1) for i, a in enumerate(digits))
    bits = [(form & dictionary).bit_count() % 2 for form in forms]
    assert all(sum(bits[2*j:2*j+2]) <= 1 for j in range(size))
    word = tuple((s, next((k for k in range(2) if bits[2*j+k]), 2)) for j, s in enumerate(signs))
    assert all(tuple(word[j] for j in scope) in allowed for scope, allowed in tables)
    assert len(binary) == 2*(size//8)
    return word, len(space[1]), len(lines)


def check_flats(rng):
    comparisons = 0
    for dimension in range(1, 5):
        for _ in range(10):
            # Identity columns force the advertised ternary dimension.
            cols = [[int(i == j) for i in range(dimension)] for j in range(dimension)]
            cols += [[rng.randrange(3) for _ in range(dimension)] for _ in range(4)]
            cols.extend(([0]*dimension, [(-v) % 3 for v in cols[0]]))
            base = [rng.randrange(3) for _ in cols]
            space = (base, list(zip(*cols)))
            words = [sum(int(v == k) << (2*j+k) for j, v in enumerate(w) for k in range(2))
                     for w in enumerate_space(space, 3)]
            lines, forms = digit_map(space)
            width = len(forms)
            raw = [tuple((w >> j) & 1 for j in range(width)) for w in words]
            assert len(hull_equations(raw, 2)) == width - 2*len(lines)
            for _ in range(100):
                mask = rng.randrange(1 << width)
                form = 0
                for j, bit_form in enumerate(forms):
                    if mask >> j & 1:
                        form ^= bit_form
                observed = {(w & mask).bit_count() % 2 for w in words}
                assert observed == ({form} if form < 2 else {0, 1})
                comparisons += 1
    return comparisons


def check_boundary():
    # Each real input gives one extension through both gates and their sum trits.
    for x, y in product(range(2), repeat=2):
        extensions = [(z, o, w, p) for z, o, w, p in product(range(3), repeat=4)
                      if z == (x+y) % 3 and o < 2 and (o == 1) == (z == 0)
                      and w == (o+y) % 3 and p < 2 and (p == 1) == (w == 0)]
        expected = int(not (x or y))
        assert extensions == [((x+y) % 3, expected, (expected+y) % 3, int(not (expected or y)))]
    # Every projective line in the ternary plane has a nonzero point in its kernel.
    flat = ([0]*4, ((1, 0, 1, 1), (0, 1, 1, 2)))
    lines, forms = digit_map(flat)
    assert len(lines) == 4
    # Set the digit-zero bit of every direction to zero. The dictionary allows it.
    assert all(form & 1 == 0 for form in forms[::2])
    assert all(0 in word for word in enumerate_space(flat, 3))


def main():
    check_boundary()
    rng = Random(732054)
    comparisons = check_flats(rng)
    print(f"{comparisons} observable-mask checks on 40 enumerated ternary flats")
    for side in (2, 4):
        size, tables, planted = print_grid(side, rng)
        rng.shuffle(tables)
        word, dimension, lines = solve_grid(size, tables)
        assert word == planted and dimension == lines == side**2
        source = [v for sign, t in word for v in (sign, int(t == 0), int(t == 1))]
        for _ in range(128):
            mask = [rng.randrange(2) for _ in source]
            expected = sum(sum(a*b for a, b in zip(mask[3*j:3*j+3], (s, t == 0, t == 1)))
                           for j, (s, t) in enumerate(planted))
            assert sum(a*b for a, b in zip(mask, source)) % 2 == expected % 2
        print(f"{side}x{side} quotient grid, {size} live symbols, {len(tables)} tables, "
              f"3^{dimension} ternary fillings, {2*lines} dictionary bits, unique verified word")


if __name__ == "__main__":
    main()
