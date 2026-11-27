"""Exact finite controls for the deterministic near-radius Hamming-ball list."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random


def multiply(x, y, field_size, modulus):
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x & field_size:
            x ^= modulus
        y >>= 1
    return result


def hash_masks(width, field_size, modulus, bucket):
    """Compute every affine hash mask, including degenerate slopes."""
    assert width <= field_size
    masks = [0] * (field_size ** 2)
    for a in range(field_size):
        for i in range(width):
            ai = multiply(a, i, field_size, modulus)
            for target in range(bucket):
                b = target ^ ai
                masks[a * field_size + b] |= 1 << i
    return masks


def base_checks():
    # Both controls use the rate and field size from the asymptotic proof.
    # The chosen irreducibles are primitive at degree 7 and irreducible at 8.
    count = pairs = 0
    settings = [(6, 1, Q(1), 128, 0b10000011),
                (8, 2, Q(1), 256, 0b100011011)]
    for m, t, delta, field_size, modulus in settings:
        c = delta / 32
        assert field_size >= max(4, m, 2 * (t + 1) / c) > field_size // 2
        bucket = int(c * field_size / (t + 1))
        masks = Counter(hash_masks(m, field_size, modulus, bucket))
        h = Q(bucket, field_size)
        cutoff = int((1 + delta) * t) + 1
        near = 1 - h * t
        far = 1 - h * cutoff + comb(cutoff, 2) * h ** 2
        assert near - far >= delta * c / 8
        for i, j in combinations(range(m), 2):
            both = (1 << i) | (1 << j)
            hits = sum(n for s, n in masks.items() if s & both == both)
            assert Q(hits, field_size ** 2) == h * h
            pairs += 1
        for d in range(1 << m):
            avoidance = Q(sum(n for s, n in masks.items() if not s & d), field_size ** 2)
            if d.bit_count() <= t:
                assert avoidance >= near
            if d.bit_count() >= cutoff:
                assert avoidance <= far
            count += 1
    return count, pairs


def matrix_square(matrix):
    size = len(matrix)
    return [[sum(matrix[i][k] * matrix[k][j] for k in range(size)) for j in range(size)] for i in range(size)]


def square_walk(side):
    """Unnormalized lazy Margulis walk, with its sixteen choices at every site."""
    size = side ** 2
    matrix = [[0] * size for _ in range(size)]
    for i in range(size):
        x, y = divmod(i, side)
        matrix[i][i] += 8
        for sign in (-1, 1):
            for step in (0, 1):
                matrix[i][((x + sign * (2 * y + step)) % side) * side + y] += 1
                matrix[i][x * side + (y + sign * (2 * x + step)) % side] += 1
    assert all(sum(row) == 16 for row in matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(size) for j in range(size))
    return matrix


def exact_walk_checks():
    # On this small square its stronger actual avoidance gap permits h=1/4.
    size = 16
    masks = hash_masks(4, 4, 0b111, 1)
    matrix = square_walk(4)
    denominator = 16
    power = 1
    while True:
        residual = max(sum(abs(size * entry - denominator) for entry in row) for row in matrix)
        norm_bound = Q(residual, size * denominator)
        if norm_bound <= Q(3, 32):
            break
        matrix = matrix_square(matrix)
        denominator *= denominator
        power *= 2
    # Symmetry bounds spectral norm off constants by this exact row-sum norm.
    assert all(entry > 0 for row in matrix for entry in row)
    length = 7
    for difference in range(16):
        allowed = [i for i in range(size) if masks[i] & difference == 0]
        a = Q(len(allowed), size)
        paths = {i: 1 for i in allowed}
        for _ in range(length - 1):
            paths = {j: sum(paths[i] * matrix[i][j] for i in allowed) for j in allowed}
        survival = Q(sum(paths.values()), size * denominator ** (length - 1))
        assert a ** length <= survival <= a * (a + norm_bound) ** (length - 1)
        if difference.bit_count() <= 1:
            assert survival >= Q(3, 4) ** length
        if difference.bit_count() >= 2:
            assert survival <= (Q(9, 16) + norm_bound) ** length
    # Since every transition is positive, these are exactly the possible
    # unions of base masks after this powered walk, with duplicates removed.
    unions = {0}
    for _ in range(length):
        unions = {s | t for s in unions for t in masks}
    return power, sorted(unions)


def threshold_words(probabilities):
    lower = Q(0)
    result = []
    for upper in sorted(set(probabilities) | {Q(1)}):
        if upper > lower:
            theta = (lower + upper) / 2
            result.append((sum(1 << i for i, value in enumerate(probabilities) if theta < value), upper - lower))
        lower = upper
    assert sum(length for _, length in result) == 1
    return result


def atom_list(weights, m, mask, q):
    total = sum(weights)

    def atom(pins, values):
        return Q(sum(w for x, w in enumerate(weights) if x & pins == values), total)

    prefixes = [0]
    pins = 0
    for i in range(m):
        bit = 1 << i
        if mask & bit:
            pins |= bit
            prefixes = [v | extra for v in prefixes for extra in (0, bit) if atom(pins, v | extra) >= q/4]
            assert len(prefixes) <= 8 / q
    words = set()
    for v in prefixes:
        mass = atom(pins, v)
        s = []
        for i in range(m):
            bit = 1 << i
            joint = atom(pins | bit, v | bit) if not (pins & bit) or v & bit else 0
            s.append(Q(joint, mass))
        words.update(w for w, _ in threshold_words(s))
    return words


def rounding_checks(unions):
    # Here the unique-coordinate majority is 111, at distance three from zero.
    # All mass is within radius two. The common-threshold list contains zero.
    three = [Q(2, 3)] * 3
    rounded = threshold_words(three)
    assert {w for w, _ in rounded} == {0, 7}
    assert sum(weight * word.bit_count() for word, weight in rounded) == 2
    rng = Random(6185)
    comparisons = 0
    for m in range(1, 8):
        for _ in range(12):
            s = [Q(rng.randrange(13), 12) for _ in range(m)]
            rounded = threshold_words(s)
            for z in range(1 << m):
                expected = sum(1 - p if z & (1 << i) else p for i, p in enumerate(s))
                assert expected == sum(weight * (w ^ z).bit_count() for w, weight in rounded)
                comparisons += 1
    # Four native bit sites, nonuniform correlated atom masses, and all centers
    # at once. Use all distinct masks occurring on the explicit powered walk.
    heavy = 0
    for _ in range(11):
        weights = [rng.randrange(8) for _ in range(16)]
        p = Q(1, 4)
        q = p * Q(3, 4) ** 7
        output = set().union(*(atom_list(weights, 4, s, q) for s in unions))
        for z in range(16):
            ball = sum(w for x, w in enumerate(weights) if (x ^ z).bit_count() <= 1)
            if ball >= p * sum(weights):
                assert min((z ^ x).bit_count() for x in output) <= 1
                heavy += 1
    return comparisons, heavy


def main():
    masks, pairs = base_checks()
    walk_power, unions = exact_walk_checks()
    rounding, centers = rounding_checks(unions)
    print(f"{masks} exact field-hash avoidance cases and {pairs} pairwise inclusion checks")
    print(f"16 exact powered-walk survival comparisons (Margulis power {walk_power}); {len(unions)} union masks")
    print(f"{rounding} threshold-rounding identities; {centers} heavy radius-one centers recovered")
    print("Coordinatewise majority fails the explicit radius-two control; common threshold succeeds.")


if __name__ == "__main__":
    main()
