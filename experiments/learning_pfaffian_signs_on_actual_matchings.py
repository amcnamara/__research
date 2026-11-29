"""Learn binary signs by characteristic-two minors and recover ternary counts."""

from functools import cache, reduce
from itertools import combinations
from operator import xor
from random import Random


@cache
def mul8(a, b):
    """Multiply in the polynomial basis of GF(256), modulo x^8+x^4+x^3+x+1."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 256:
            a ^= 0x11b
        b >>= 1
    return result


@cache
def inv8(a):
    assert a
    return next(b for b in range(1, 256) if mul8(a, b) == 1)


def pfaffian(matrix, binary):
    add = xor if binary else lambda a, b: (a + b) % 3
    mul = mul8 if binary else lambda a, b: a * b % 3
    neg = (lambda a: a) if binary else lambda a: -a % 3
    inv = inv8 if binary else lambda a: a  # both ternary units are self-inverse
    return alternating_elimination(matrix, add, mul, neg, inv)


def alternating_elimination(matrix, add, mul, neg, inv):
    """Pfaffian over a field with zero and one encoded as 0 and 1."""
    n = len(matrix)
    if n % 2:
        return 0
    A = [row.copy() for row in matrix]
    value = 1
    for i in range(0, n, 2):
        j = next((j for j in range(i + 1, n) if A[i][j]), None)
        if j is None:
            return 0
        if j != i + 1:
            A[j], A[i+1] = A[i+1], A[j]
            for row in A:
                row[j], row[i+1] = row[i+1], row[j]
            value = neg(value)
        pivot = A[i][i+1]
        value = mul(value, pivot)
        reciprocal = inv(pivot)
        for a, b in combinations(range(i+2, n), 2):
            delta = add(mul(A[i+1][a], A[i][b]), neg(mul(A[i][a], A[i+1][b])))
            A[a][b] = add(A[a][b], mul(delta, reciprocal))
            A[b][a] = neg(A[a][b])
    return value


def crossings(edges):
    return {1 << i | 1 << j for i, (a, b) in enumerate(edges)
            for j, (c, d) in enumerate(edges[:i]) if a < c < b < d or c < a < d < b}


def binary_features(m, panels):
    base = [0, *(1 << i for i in range(m))]
    result = [{term} for term in base]
    for panel in panels:
        bits = [1 << i for i in range(m) if panel >> i & 1]
        result.extend({term | bit for bit in bits} for term in base)
    return result


def weighted_moments(n, edges, weights, polynomials):
    A = [[0] * n for _ in range(n)]
    for (a, b), w in zip(edges, weights):
        A[a][b] = A[b][a] = w

    @cache
    def minor(removed):
        remaining = [i for i in range(n) if not removed >> i & 1]
        return pfaffian([[A[a][b] for b in remaining] for a in remaining], True)

    @cache
    def monomial(bits):
        used = 0
        coefficient = 1
        while bits:
            bit = bits & -bits
            e = bit.bit_length() - 1
            a, b = edges[e]
            ports = (1 << a) | (1 << b)
            if used & ports:
                return 0
            used |= ports
            coefficient = mul8(coefficient, weights[e])
            bits ^= bit
        return mul8(coefficient, minor(used))

    return [reduce(xor, (monomial(t) for t in poly), 0) for poly in polynomials]


def solve(feature_count, equations):
    basis = {}
    for bits, target in equations:
        while bits:
            pivot = bits & -bits
            if pivot not in basis:
                basis[pivot] = bits, target
                break
            row, rhs = basis[pivot]
            bits, target = bits ^ row, target ^ rhs
        if not bits and target:
            return None
    answer = 0
    for pivot, (row, rhs) in sorted(basis.items(), reverse=True):
        if rhs ^ ((row & answer).bit_count() & 1):
            answer |= pivot
    assert answer < 1 << feature_count
    return answer


def learn(n, edges, panels, seed):
    polys = binary_features(len(edges), panels)
    q = crossings(edges)
    rng = Random(seed)
    equations = []
    for _ in range(len(polys) + 12):
        weights = [rng.randrange(256) for _ in edges]
        *xs, y = weighted_moments(n, edges, weights, [*polys, q])
        for i in range(8):
            equations.append((sum(((x >> i) & 1) << j for j, x in enumerate(xs)), (y >> i) & 1))
    return solve(len(polys), equations)


def walsh_count(n, edges, panels, learned, weights):
    width = len(edges) + 1
    affine = [(learned >> (i*width)) & ((1 << width)-1) for i in range(len(panels)+1)]
    count = 0
    for z in range(1 << len(panels)):
        exponent = reduce(xor, (a for j, a in enumerate(affine[1:]) if z >> j & 1), affine[0])
        for mask in range(1 << len(panels)):
            signed = reduce(xor, (p for j, p in enumerate(panels) if mask >> j & 1), exponent >> 1)
            constant = (exponent & 1) ^ ((mask & z).bit_count() & 1)
            matrix = [[0]*n for _ in range(n)]
            for e, ((a, b), w) in enumerate(zip(edges, weights)):
                matrix[a][b] = (-w if (signed >> e) & 1 else w) % 3
                matrix[b][a] = -matrix[a][b] % 3
            count += (-1)**constant * pfaffian(matrix, False)
    return count * pow(2, -len(panels), 3) % 3


def perfect_matchings(n, edges):
    def extend(remaining, chosen):
        if not remaining:
            yield chosen
            return
        a = min(remaining)
        for e, (i, j) in enumerate(edges):
            if i == a and j in remaining:
                yield from extend(remaining - {i, j}, chosen | (1 << e))
    return list(extend(set(range(n)), 0))


def evaluate(poly, mask):
    return sum(mask & t == t for t in poly) % 2


def direct_weight(mask, weights, binary):
    value = 1
    for i, w in enumerate(weights):
        if mask >> i & 1:
            value = mul8(value, w) if binary else value * w % 3
    return value


def check_fit(n, edges, panels, masks, weights_to_test):
    polys = binary_features(len(edges), panels)
    q = crossings(edges)
    expected = solve(len(polys), [(sum(evaluate(p, x) << j for j, p in enumerate(polys)),
                                   evaluate(q, x)) for x in masks])
    fit = learn(n, edges, panels, 29471 + len(edges) + sum(panels))
    assert (fit is None) == (expected is None)
    if weights_to_test is None:
        assert fit is None
        return 0
    assert fit is not None
    assert all(sum(evaluate(p, x) for i, p in enumerate(polys) if fit >> i & 1) % 2
               == evaluate(q, x) for x in masks)
    queries = 0
    for weights in weights_to_test:
        assert walsh_count(n, edges, panels, fit, weights) == sum(
            direct_weight(x, weights, False) for x in masks) % 3
        queries += 1
    return queries


def main():
    edges = [(i, j) for i in range(3) for j in range(3, 6)]
    masks = perfect_matchings(6, edges)
    assert len(masks) == 6
    assert check_fit(6, edges, [], masks, None) == 0
    diagonal = sum(1 << e for e, (i, j) in enumerate(edges) if j == i + 3)
    pairs = [(i, j) for i in range(len(edges)) for j in range(i + 1, len(edges))]
    unit_and_pairs = [{0}, *[{1 << i} for i in range(len(edges))],
                      *[{(1 << i) | (1 << j)} for i, j in pairs]]
    rng = Random(397563)
    controls = 0
    for _ in range(12):
        t = [rng.randrange(256) for _ in edges]
        obtained = weighted_moments(6, edges, t, unit_and_pairs)
        for p, value in zip(unit_and_pairs, obtained):
            assert value == reduce(xor, (direct_weight(x, t, True) for x in masks if evaluate(p, x)), 0)
            controls += 1
    assert all(any(((x & diagonal).bit_count() & 1) != ((x >> e & 1) ^ flip) for x in masks)
               for e in range(9) for flip in (0, 1))
    queries = 0
    for panel in (1, diagonal):
        weights = [[(keep >> e) & 1 for e in range(9)] for keep in range(1 << 9)]
        queries += check_fit(6, edges, [panel], masks, weights)
    tetra = list(combinations(range(4), 2))
    queries += check_fit(4, tetra, [], perfect_matchings(4, tetra),
                         [[rng.randrange(3) for _ in tetra] for _ in range(32)])
    # Interleave the orders of two components to exercise nonlocal crossing terms.
    doubled = [(2*i+a, 2*j+a) for a in (0, 1) for i, j in edges]
    tables = perfect_matchings(12, doubled)
    assert len(tables) == 36
    assert check_fit(12, doubled, [diagonal], tables, None) == 0
    queries += check_fit(12, doubled, [diagonal, diagonal << 9], tables,
                         [[rng.randrange(3) for _ in doubled] for _ in range(40)])
    print(f"{controls} GF(256) minor identities; K3,3 affine fit rejected, both one-panel fits recovered.")
    print(f"{queries} weighted queries verified, including all 512 deletions for each K3,3 panel,"
          " plus zero- and two-panel ternary Walsh controls.")


if __name__ == "__main__":
    main()
