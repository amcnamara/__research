"""Exact controls for constant directions, corrected tangent words and Fourier evidence."""

from fractions import Fraction
from itertools import combinations, product
from random import Random


def sign(bit):
    return 1 - 2 * bit


def parity(mask):
    return mask.bit_count() & 1


def value(monomials, x):
    return sum((x & mask) == mask for mask in monomials) % 2


def solve(rows):
    pivots = {}
    for mask, bit in rows:
        while mask:
            p = mask.bit_length() - 1
            if p not in pivots:
                pivots[p] = (mask, bit)
                break
            other, rhs = pivots[p]
            mask, bit = mask ^ other, bit ^ rhs
        else:
            if bit:
                return None
    result = 0
    for p, (mask, bit) in sorted(pivots.items()):
        if parity(mask & result) != bit:
            result |= 1 << p
    return result


def mixed(f, left, right, x):
    return f[x] ^ f[x ^ left] ^ f[x ^ right] ^ f[x ^ left ^ right]


def affine(coeff, x):
    return parity(coeff & (1 | x << 1))


def mixed_coeff(f, dim, left, right):
    constant = mixed(f, left, right, 0)
    code = constant | sum((mixed(f, left, right, 1 << a) ^ constant) << (a + 1)
                          for a in range(dim))
    assert all(affine(code, x) == mixed(f, left, right, x) for x in range(len(f)))
    return code


def corrections(edges, dirs, f, dim, flexible):
    stride = dim + 1
    count = stride * len(dirs)
    rows = []
    for e, (i, j, k) in enumerate(edges):
        first = mixed_coeff(f, dim, dirs[i], dirs[j])
        second = mixed_coeff(f, dim, dirs[i], dirs[k])
        for c in range(stride):
            mask = sum(1 << (site * stride + c) for site in (i, j, k))
            if flexible and (first ^ second) & (1 << c):
                mask |= 1 << (count + e)
            rows.append((mask, (second >> c) & 1))
    solution = solve(rows)
    if solution is None:
        return None
    coeffs = [(solution >> (site * stride)) % (1 << stride) for site in range(len(dirs))]
    directions = [(solution >> (count + e)) & 1 for e in range(len(edges))]
    return coeffs, directions


def check_tangents(edges, dirs, f, dim):
    n = len(f)
    flexible = corrections(edges, dirs, f, dim, True)
    rigid = corrections(edges, dirs, f, dim, False)
    corrected = int(flexible is not None)
    flexible_only = int(flexible is not None and rigid is None)
    # Optimize actual left parity separately on every full seed and then fix
    # coordinates greedily on the uncorrected tangent seeds.
    raw_sum = [0] * n
    optimizable = [{} for _ in range(n)]
    equalities = 0
    for e, (i, j, k) in enumerate(edges):
        l, r, t = (dirs[a] for a in (i, j, k))
        direction = l ^ r ^ t
        target = sign((e * 7 + 2) % 5 < 2)
        for x in range(n):
            word = f[x] ^ f[x ^ l] ^ f[x ^ r] ^ f[x ^ t]
            raw_sum[x] += target * sign(word)
            table = optimizable[x]
            table[i] = table.get(i, 0) + target * sign(f[x ^ r] ^ f[x ^ t])
            assert word ^ mixed(f, l, t, x) == f[x ^ r] ^ f[x ^ r ^ direction]
            assert word ^ mixed(f, l, r, x) == f[x ^ t] ^ f[x ^ t ^ direction]
            if flexible is not None:
                coeffs, endpoint = flexible
                correction = affine(coeffs[i] ^ coeffs[j] ^ coeffs[k], x)
                shift = t if endpoint[e] else r
                assert word ^ correction == f[x ^ shift] ^ f[x ^ shift ^ direction]
            equalities += 2
    optimal = [sum(map(abs, line.values())) for line in optimizable]
    assert all(high >= low for high, low in zip(optimal, raw_sum))
    choices = list(range(n))
    for d in range(dim):
        halves = [[x for x in choices if (x >> d) & 1 == v] for v in (0, 1)]
        choices = max(halves, key=lambda part: sum(optimal[x] for x in part))
    assert n * optimal[choices[0]] >= sum(optimal)
    return equalities, corrected, flexible_only


def check_radical_and_prefix(f, dim):
    n = len(f)
    deriv = [sum(sign(f[x] ^ f[x ^ u]) for x in range(n)) for u in range(n)]
    amps = [sum(sign(f[x] ^ parity(w & x)) for x in range(n)) for w in range(n)]
    assert sum(a * a for a in amps) == n * n
    radical = [u for u in range(n) if abs(deriv[u]) == n]
    words = [w for w in range(n) if all(sign(parity(w & u)) * n == deriv[u] for u in radical)]
    assert words
    for u in range(n):
        expected = Fraction(sum(sign(parity(w & u)) for w in words), len(words))
        assert expected == (Fraction(deriv[u], n) if u in radical else 0)
        assert u in radical or 2 * abs(deriv[u]) <= n
    for width in range(dim + 1):
        for prefix in range(1 << width):
            measured = Fraction(sum(amps[w] ** 2 for w in range(prefix, n, 1 << width)), n * n)
            shifts = range(1 << width)
            formula = Fraction(sum(deriv[u] * sign(parity(prefix & u)) for u in shifts), n * len(shifts))
            assert formula == measured
    return 2 * n - 1


def case(left_count, right_count):
    dim = left_count + right_count - 1
    dirs = [1 << j for j in range(dim)] + [0]
    edges = [(i, j, k) for i in range(left_count)
             for j, k in combinations(range(left_count, left_count + right_count), 2)]
    return dirs, edges, dim


def main():
    rng = Random(20261127)
    eqs = feasible = orientation = prefix = models = 0
    for left, right in ((1, 3), (1, 4), (2, 4)):
        dirs, edges, dim = case(left, right)
        basis = [mask for mask in range(1, 1 << dim) if mask.bit_count() <= 3]
        polys = [[mask for j, mask in enumerate(basis) if bits & (1 << j)]
                 for bits in range(1 << len(basis))] if dim == 3 else [
                     [mask for mask in basis if rng.randrange(2)] for _ in range(48)]
        for p in polys:
            f = [value(p, x) for x in range(1 << dim)]
            e, ok, oriented = check_tangents(edges, dirs, f, dim)
            eqs += e
            feasible += ok
            orientation += oriented
            prefix += check_radical_and_prefix(f, dim)
            models += 1
    f = [value([7], x) for x in range(8)]
    # The distinct directions are the left site, first right site, second
    # right site in the three-edge case; the final right site's direction is 0.
    ideal = sum(sign(f[x] ^ f[x ^ 7]) for x in range(8))
    bare = sum(sign(f[x] ^ f[x ^ 1] ^ f[x ^ 2] ^ f[x ^ 4]) for x in range(8))
    assert (ideal, bare) == (4, 0)
    assert 0 < feasible < models
    print(f"{models} explicit phases, {eqs:,} oriented tangent identities, "
          f"{prefix:,} Fourier-prefix masses and {models} constant-direction controls")
    print(f"{feasible} exact affine systems, {orientation} needing endpoint choice over fixed orientation")
    print("three-direction cubic: signed derivative 1/2, uncorrected tangent 0, corrected 1/2")


if __name__ == "__main__":
    main()
