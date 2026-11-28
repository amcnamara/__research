"""Exact controls for regularizing signed NAE four-face blocks and reading a projector."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


FANO = tuple(tuple((s + k) % 7 + 1 for k in (0, 1, 3)) for s in range(7))
COLUMN_FIXTURE = (
    (-3, 4, 6), (-1, 5, 6), (-1, 2, 3), (1, 3, -6), (1, 4, -6),
    (4, -5, 6), (3, 4, -5), (2, -4, 5), (2, 3, -4), (-1, 2, 5),
    (1, -2, 4), (-1, 4, 5), (-2, 4, 6), (1, 3, -4), (3, 5, -6),
)


def signed_value(word, literal):
    return word[abs(literal) - 1] * (1 if literal > 0 else -1)


def loss(clauses, word):
    return sum(abs(sum(signed_value(word, lit) for lit in row)) == 3 for row in clauses)


def internal_blocks(source, n):
    return [(*row, n + i + 1) for i, row in enumerate(source)]


def regular_blocks(source):
    n = max(abs(v) for row in source for v in row)
    base = internal_blocks(source, n)
    width = n + len(source)
    degrees = Counter(abs(lit) for row in base for lit in row)
    k = max(degrees.values()) + 3
    q = k

    def site(layer, old):
        return layer * width + abs(old) if old > 0 else -(layer * width + abs(old))

    blocks = [tuple(site(layer, lit) for lit in row)
              for layer in range(4 * q) for row in base]
    for i in range(1, width + 1):
        for a in range(q):
            for shift in range(k - degrees[i]):
                b = q + (a + shift) % q
                blocks.append((site(2*a, i), -site(2*a+1, i),
                               site(2*b, i), -site(2*b+1, i)))
    return n, width, k, q, blocks


def rank_mod_prime(rows, prime=1009):
    pivots = {}
    for row in rows:
        vector = {abs(v): (1 if v > 0 else prime - 1) for v in row}
        while vector:
            i = min(vector)
            factor = vector[i]
            if i not in pivots:
                inv = pow(factor, -1, prime)
                pivots[i] = {j: x * inv % prime for j, x in vector.items()}
                break
            for j, x in pivots[i].items():
                val = (vector.get(j, 0) - factor*x) % prime
                if val:
                    vector[j] = val
                else:
                    vector.pop(j, None)
    return len(pivots)


def check_regular(source, expected_optimum):
    n, width, k, q, blocks = regular_blocks(source)
    faces = [face for row in blocks for face in combinations(row, 3)]
    number_sites = 4 * q * width
    assert len(faces) == k * number_sites
    assert len({tuple(sorted(map(abs, face))) for face in faces}) == len(faces)
    degrees = Counter(abs(lit) for face in faces for lit in face)
    assert len(degrees) == number_sites and set(degrees.values()) == {3*k}
    best = min(product((-1, 1), repeat=n), key=lambda x: loss(source, x))
    opt = loss(source, best)
    assert opt == expected_optimum
    private = tuple(-1 if sum(signed_value(best, v) for v in row) > 0 else 1
                    for row in source)
    word = (best + private) * (4*q)
    assert loss(faces, word) == 4*q*opt
    # The predicted real kernel supplies the upper bound on rank; integer
    # row reduction modulo a prime independently supplies the matching lower bound.
    assert rank_mod_prime(blocks) == number_sites - (2*q+1)*n
    if not opt:
        counts = Counter()
        for row in faces:
            vals = [signed_value(word, lit) for lit in row]
            counts[abs(row[vals.index(-sum(vals))])] += 1
        assert len(counts) == number_sites and set(counts.values()) == {k}
    print(f"{len(source)} source rows, {number_sites} regular sites, {len(faces)} distinct "
          f"faces, K={k}, nullity={(2*q+1)*n}, lifted minimum {4*q*opt}.")


def inverse(matrix):
    n = len(matrix)
    aug = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
           for i, row in enumerate(matrix)]
    for i in range(n):
        pivot = aug[i][i]
        assert pivot  # Positive definite input has positive elimination pivots.
        aug[i] = [v / pivot for v in aug[i]]
        for j in range(n):
            if j != i:
                factor = aug[j][i]
                aug[j] = [v - factor*w for v, w in zip(aug[j], aug[i], strict=True)]
    return [row[n:] for row in aug]


def check_columns():
    n = 6
    rows = [[int(j in row) - int(-j in row) for j in range(1, n+1)]
            for row in COLUMN_FIXTURE]
    gram = [[int(i == j) + sum(row[i]*row[j] for row in rows)
             for j in range(n)] for i in range(n)]
    inv = inverse(gram)
    for i, row in enumerate(gram):
        assert [sum(x*y for x, y in zip(row, col, strict=True)) for col in zip(*inv)] == [
            int(i == j) for j in range(n)]
    old_columns = list(zip(*inv))
    old_columns.extend(tuple(-sum(x*y for x, y in zip(line, row, strict=True)) for line in inv)
                       for row in rows)
    assert all(0 not in col for col in old_columns)
    losses = tuple(loss(COLUMN_FIXTURE, [1 if x > 0 else -1 for x in col])
                   for col in old_columns)
    assert losses == (1,3,3,3,2,3, 1,2,3,3,1,2,3,2,3,3,2,2,2,1,2)
    assert sum(loss(COLUMN_FIXTURE, x) == 0 for x in product((-1, 1), repeat=n)) == 2
    # P_U is the pair means plus one alternating difference direction.
    _, _, _, q, _ = regular_blocks(COLUMN_FIXTURE)
    w = tuple((1 if i % 2 == 0 else -1) * (1 if i < 2*q else -1) for i in range(4*q))
    for j in range(4*q):
        col = [Fraction(i//2 == j//2, 2) + Fraction(w[i]*w[j], 4*q) for i in range(4*q)]
        assert all(col)
        differences = [col[2*i] - col[2*i+1] for i in range(2*q)]
        assert all(v == differences[0] for v in differences[:q])
        assert all(v == -differences[0] for v in differences[q:])
    print(f"All {len(old_columns)} base and {4*q*len(old_columns)} regular projector columns "
          "miss at least one original row in each layer.")
    # Regular column indices are a pair (layer, base site). Opposite
    # seeds in a left pair remove the mean of that pair. Combining two
    # of those differences realizes four columns of the full projector.
    coeff = [2 * old_columns[3][i] - old_columns[19][i] for i in range(n)]
    full = coeff + [-sum(a*b for a, b in zip(row, coeff, strict=True)) for row in rows]
    assert all(v > 0 for v in full[:n]) and all(v < 0 for v in full[n:])
    assert min(map(abs, full)) == Fraction(1929, 111940)
    signs = tuple(1 if v > 0 else -1 for v in full)
    _, _, _, _, blocks = regular_blocks(COLUMN_FIXTURE)
    word = tuple(layer_sign * v for layer_sign in w for v in signs)
    assert all(sum(signed_value(word, v) for v in block) == 0 for block in blocks)
    print(f"Four columns give zero loss on {4*len(blocks)} native rows; "
          f"base minimum absolute coordinate {min(map(abs, full))}.")


if __name__ == "__main__":
    for vals in product((-1, 1), repeat=4):
        assert sum(len(set(triple)) == 1 for triple in combinations(vals, 3)) == sum(vals)**2 // 4
    check_regular(((1, -2, 3),), 0)
    check_regular(FANO, 1)
    check_regular(COLUMN_FIXTURE, 0)
    check_columns()
