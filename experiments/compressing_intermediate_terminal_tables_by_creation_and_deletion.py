"""Binary controls for first-order dimension, compressed pencils and shared-wire readout."""

from functools import reduce
from itertools import combinations
from operator import xor
from random import Random

from cancellation_cost_for_symmetric_tables_on_repeated_native_masks import operators, tensor
from isolated_words_from_private_linear_fibers import basis, invertible, kernel, transpose
from learning_pfaffian_signs_on_actual_matchings import inv8, mul8


def terms(poly):
    while poly:
        low = poly & -poly
        yield low.bit_length() - 1
        poly ^= low


def multiply(f, g):
    result = 0
    for i in terms(f):
        for j in terms(g):
            if not i & j:
                result ^= 1 << (i | j)
    return result


def linear(row):
    return sum(1 << (1 << j) for j in terms(row))


def substitute(f, forms):
    return reduce(xor, (reduce(multiply, (linear(forms[i]) for i in terms(s)), 1)
                        for s in terms(f)), 0)


def translate(f, w):
    return sum(1 << (s ^ w) for s in terms(f))


def intrinsic(f, n):
    return len(basis([f, *(op(f) for op in operators(n))])) - n - 1


def systematic(rows):
    rows = basis(rows)
    for pivot in sorted((r & -r for r in rows), reverse=True):
        r = next(row for row in rows if row & -row == pivot)
        rows = [s ^ r if s != r and s & pivot else s for s in rows]
    return sorted(rows, key=lambda v: v & -v)


def pencil(sites, forms, s):
    """Data/auxiliary matrix with one diagonal selector for every site."""
    n = len(sites)
    p = n + len(forms)
    rows = [r ^ (1 << i) ^ (1 << (p+i)) for i, r in enumerate(sites)]
    for j, form in enumerate(forms):
        for i in terms(form):
            rows[i] |= 1 << (n+j)
    rows.extend(forms)
    rows.extend((1 << i) | (((s >> i) & 1) << (p+i)) for i in range(n))
    return invertible(rows)


def compress(f, n, check_pencils):
    w = next(terms(f))
    anchored = translate(f, w)
    g = 1
    sites = [0] * n
    for i in range(n):
        singleton = 1 << i
        if anchored >> singleton & 1:
            sites[i] |= singleton
            g = multiply(g, 1 | (1 << singleton))
        for j in range(i):
            pair = singleton | (1 << j)
            q = ((anchored >> pair) ^ ((anchored >> singleton) & (anchored >> (1 << j)))) & 1
            if q:
                sites[i] |= 1 << j
                sites[j] |= singleton
                g = multiply(g, 1 | (1 << pair))
    residual = multiply(anchored, g)
    gradients = [op(residual) for op in operators(n)[1::2]]
    # Transposed gradient columns are binary linear constraints on null directions.
    rows = systematic(transpose(gradients, 1 << n))
    k = len(rows)
    assert intrinsic(f, n) == k
    pivots = [(r & -r).bit_length() - 1 for r in rows]
    embed = [sum(1 << pivots[i] for i in terms(mask)) for mask in range(1 << k)]
    small_f = sum(((anchored >> s) & 1) << i for i, s in enumerate(embed))
    small_g = sum(((g >> s) & 1) << i for i, s in enumerate(embed))
    h = multiply(small_f, small_g)
    assert multiply(g, substitute(h, rows)) == anchored
    if check_pencils:
        for s in range(1 << n):
            assert reduce(xor, (pencil(sites, [rows[j] for j in terms(t)], s)
                                for t in terms(h)), 0) == ((anchored >> s) & 1)
    return k


def pin(f, i, bit):
    mask = (1 << i) - 1
    return sum(1 << ((s & mask) | ((s >> 1) & ~mask)) for s in terms(f)
               if (s >> i) & 1 == bit)


def local_controls(rng):
    counts = [0] * 4
    pinned = 0
    for f in range(1, 256):
        k = compress(f, 3, True)
        counts[k] += 1
        for i in range(3):
            for bit in (0, 1):
                child = pin(f, i, bit)
                if child:
                    assert 0 <= intrinsic(child, 2) <= k
                    pinned += 1
    assert counts == [135, 0, 0, 120]
    for n in range(4, 8):
        for run in range(12):
            f = rng.getrandbits(1 << n) or 1
            compress(f, n, n <= 5 and run < 4)
    return pinned


def join(left, right, shared, external_left, external_right):
    """Both children list shared bits first, in the same order."""
    result = 0
    for x in range(1 << external_left):
        for y in range(1 << external_right):
            a = left >> (x << shared)
            b = right >> (y << shared)
            mask = (a & b) & ((1 << (1 << shared))-1)
            if mask.bit_count() & 1:
                result |= 1 << (x | (y << external_left))
    return result


def join_controls(rng):
    tested = 0
    for n in (2, 3, 4):
        for _ in range(80):
            left, right = (rng.randrange(1, 1 << (1 << n)) for _ in range(2))
            total = intrinsic(left, n) + intrinsic(right, n)
            assert intrinsic(tensor(n, left, right), 2*n) == total
            s = rng.randint(1, n)
            out = join(left, right, s, n-s, n-s)
            if out:
                assert intrinsic(out, 2*(n-s)) <= total
                for pattern in terms(out):
                    x = pattern & ((1 << (n-s))-1)
                    y = pattern >> (n-s)
                    words = [z for z in range(1 << s)
                             if (left >> ((x << s) | z)) & (right >> ((y << s) | z)) & 1]
                    # Prefix-pin the joint face and retain an odd child.
                    viable = words
                    for bit in range(s):
                        zero = [z for z in viable if not z >> bit & 1]
                        viable = zero if len(zero) % 2 else [z for z in viable if z >> bit & 1]
                    assert len(viable) == 1 and viable[0] in words
                    tested += 1
    assert join(129, 129, 2, 1, 1) == 9
    return tested


def broad_boundary(rng):
    # F = product(1+X_i) * (1+l_1 l_2 l_3). Its complete table has 2^36 entries.
    n = 36
    cols = [1, 2, 4] + [rng.randrange(1, 8) for _ in range(n-3)]
    rows = transpose(cols, 3)
    triples = [t for t in combinations(range(n), 3) if invertible([cols[i] for i in t])]
    constraints = []
    for _ in range(12):
        z = [rng.randrange(2, 256) for _ in cols]
        factors = [1 ^ x for x in z]
        ratios = [mul8(x, inv8(factor)) for x, factor in zip(z, factors)]
        primary = reduce(mul8, factors, 1)
        total, incident = 1, [0] * n
        for i, j, k in triples:
            contribution = mul8(mul8(ratios[i], ratios[j]), ratios[k])
            total ^= contribution
            for site in (i, j, k):
                incident[site] ^= contribution
        value = mul8(primary, total)
        observations = []
        for i in range(n):
            at_zero = mul8(mul8(primary, inv8(factors[i])), total ^ incident[i])
            derivative = mul8(value ^ at_zero, inv8(z[i]))
            observations.append(derivative ^ value ^ mul8(z[i], at_zero))
        constraints.extend(transpose(observations, 8))
    assert systematic(constraints) == systematic(rows)
    assert len(kernel(constraints, n)) == n-3
    return len(triples)


def main():
    rng = Random(11837)
    pinned = local_controls(rng)
    descents = join_controls(rng)
    triples = broad_boundary(rng)
    print(f'255 ternary and 48 larger normal forms; {pinned} nonzero single-bit pins.')
    print(f'240 joins and products, {descents} checked assignments from odd faces.')
    print(f'36-site weighted derivative oracle recovered all 3 directions from {triples} cubic minors.')


if __name__ == '__main__':
    main()
