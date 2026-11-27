"""Exact finite tests of cubic extraction on binary headed matrix spaces."""
from itertools import combinations, product
from random import Random

from rank_one_intertwiner_groups import (
    basis, combine, mul, outer, qualified, reduce_word, regular, scramble, unit
)


def insert(pivots, row):
    while row and row.bit_length()-1 in pivots:
        row ^= pivots[row.bit_length()-1]
    if row:
        pivots[row.bit_length()-1] = row


def linear_constraints(offset, directions, n, weighted):
    """Boolean coefficient linear consequences of bare or coordinate-weighted minors."""
    t = len(directions)
    monomials = [sum(1 << j for j in subset)
                 for d in range(4) for subset in combinations(range(t), d)]
    slots = {mon: i for i, mon in enumerate(monomials)}
    # Every matrix cell is a list of affine monomials in the coefficient word.
    forms = [[1 << i for i, z in enumerate(directions) if z >> cell & 1]
             + ([0] if offset >> cell & 1 else [])
             for cell in range(n*n)]

    def times(first, second):
        out = 0
        for a, b in product(first, second):
            out ^= 1 << slots[a | b]
        return out

    span = {}
    pairs = list(combinations(range(n), 2))
    for (i, j), (k, l) in product(pairs, repeat=2):
        minor = times(forms[i*n+k], forms[j*n+l]) ^ times(forms[i*n+l], forms[j*n+k])
        insert(span, minor)
        if weighted and minor:
            terms = []
            while minor:
                bit = minor & -minor
                terms.append(monomials[bit.bit_length()-1])
                minor ^= bit
            for h in range(t):
                insert(span, times(terms, [1 << h]))
    return [row for pivot, row in span.items() if pivot <= t]


def impose(offset, directions, equations):
    """Solve affine forms in coefficient coordinates and map the result to matrices."""
    pivots = {}
    for row in equations:
        insert(pivots, row)
    if 0 in pivots:
        return None
    t = len(directions)
    particular = 1
    homogeneous = [1 << i for i in range(1, t+1) if i not in pivots]
    for i in sorted(pivots):
        if (pivots[i] & particular).bit_count() % 2:
            particular ^= 1 << i
        for j, word in enumerate(homogeneous):
            if (pivots[i] & word).bit_count() % 2:
                homogeneous[j] ^= 1 << i
    return offset ^ combine(directions, particular >> 1), [
        combine(directions, word >> 1) for word in homogeneous]


def close_once(space, n, weighted):
    offset, directions = space
    return impose(offset, directions, linear_constraints(offset, directions, n, weighted))


def restricted_to(space, old):
    return space is None or not any(reduce_word(m, old) for m in [space[0], *space[1]])


def check_noise():
    rng = Random(3101)
    counts = dict(mixed=0, clipped=0, headed=0, quadratic_survival=0)
    for n, modulus in [(4, 0b10011), (5, 0b100101), (6, 0b1000011)]:
        for _ in range(7):
            # The contaminating maps can use every input column, with a common
            # output quotient of dimension exactly two.
            field = [regular(1 << i, modulus) for i in range(n)]
            low = [outer(rng.randrange(1, 1 << (n-2)), rng.randrange(1, 1 << n), n)
                   for _ in range(4)]
            left, right = scramble(n, rng), scramble(n, rng)
            low = [mul(mul(left, z, n), right, n) for z in low]
            mixed = [mul(mul(left, z, n), right, n) for z in field] + low
            words = list(basis(mixed).values())
            rng.shuffle(words)
            for i in range(len(words)-1):
                words[i] ^= words[i+1]
            small = basis(low)
            whole = close_once((0, words), n, weighted=True)
            assert restricted_to(whole, small)
            counts['mixed'] += 1
            # The detector also works on an arbitrary affine pre-restriction.
            clipped = close_once((words[0], words[1:-1]), n, weighted=True)
            assert restricted_to(clipped, small)
            counts['clipped'] += 1
            head_eq = 1 | sum((word & 1) << (i+1) for i, word in enumerate(words))
            chart = impose(0, words, [head_eq])
            if chart:
                simple = close_once(chart, n, weighted=False)
                counts['quadratic_survival'] += not restricted_to(simple, small)
                assert restricted_to(close_once(chart, n, weighted=True), small)
                counts['headed'] += 1
    return counts


def check_decoys():
    n, poly = 6, 0b1000011
    field = [regular(1 << j, poly) for j in range(n)]
    decoys = [unit(2, 2, n), unit(2, 3, n), unit(3, 2, n)]
    rng = Random(31)
    total = 0
    for _ in range(12):
        low = [outer(1, 1, n)] + [outer(rng.randrange(1, 4), rng.randrange(1, 4), n)
                                    for _ in range(3)]
        old = basis(low)
        words = list(basis([*field, *decoys, *low]).values())
        head_eq = 1 | sum((z & 1) << (i+1) for i, z in enumerate(words))
        chart = impose(0, words, [head_eq])
        cut = close_once(chart, n, weighted=True)
        clean = close_once(cut, n, weighted=False)
        assert restricted_to(clean, old) and clean
        total += len(qualified(low, n))
    return total


def check_disjunction():
    rng = Random(40)
    totals = [0, 0]
    for _ in range(60):
        a = [rng.randrange(1 << 4) for _ in range(rng.randrange(5))]
        b = [rng.randrange(1 << 4) for _ in range(rng.randrange(5))]

        def embed(m, off):
            return sum(unit(i+off, j+off, 4) for i, j in product(range(2), repeat=2)
                       if m & unit(i, j, 2))

        expected = len(qualified(a, 2)) + len(qualified(b, 2))
        joined = [embed(z, 0) for z in a] + [embed(z, 2) for z in b]
        assert len(qualified(joined, 4, 5, 5)) == expected
        totals[0] += 1
        totals[1] += expected
    return totals


if __name__ == "__main__":
    print("one-pass cubic extraction:", check_noise())
    print("qualified points across twelve decoy-removal charts:", check_decoys())
    print("block sums and qualified points:", check_disjunction())
