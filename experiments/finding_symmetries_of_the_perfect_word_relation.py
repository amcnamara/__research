"""Independently check low-degree normalizing maps on native NAE truth tables."""

from itertools import combinations, permutations

from affine_orbit_tests_for_native_pair_merges import (
    apply_columns, echelon, native_coeff, parity, solutions,
)


ROWS = [(1, -3, 4), (1, 4, -5), (2, -4, 5), (1, 2, 5), (3, 4, -5)]


def table(n, predicate):
    return sum(int(bool(predicate(x))) << x for x in range(1 << n))


def entries(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def failed(row, x):
    labels = [(x >> (abs(i) - 1) & 1) ^ (i < 0) for i in row]
    return len(set(labels)) == 1


def products(n, degree):
    for count in range(min(n, degree) + 1):
        for subset in combinations(range(n), count):
            mask = sum(1 << i for i in subset)
            yield table(n, lambda x: x & mask == mask)


def translated(bits, direction):
    return sum(1 << (x ^ direction) for x in entries(bits))


def residue(basis, value):
    for j in sorted(basis, reverse=True):
        if value >> j & 1:
            value ^= basis[j]
    return value


def zero_rows(columns, target):
    support = target
    for column in columns:
        support |= column
    for j in entries(support):
        coeff = sum((col >> j & 1) << i for i, col in enumerate(columns))
        yield (coeff << 1) | (target >> j & 1)


def triggers(n, rows, direction, target, degree, ideal_degree):
    polys = [table(n, lambda x: failed(row, x)) for row in rows]
    ideal = echelon(p & mon for p in polys for mon in products(n, ideal_degree - 2))
    terms = list(products(n, degree))
    equations = list(zero_rows([h ^ translated(h, direction) for h in terms], 0))
    for p in polys:
        delta = p ^ translated(p, direction)
        equations.extend(zero_rows([residue(ideal, h & delta) for h in terms], 0))
    equations.extend(zero_rows([residue(ideal, h & target) for h in terms],
                               residue(ideal, target)))
    basis = solutions(equations, len(terms))
    if not basis:
        return set()
    base, *other_points = basis
    shifts = [point ^ base for point in other_points]
    return {apply_columns(terms, base ^ apply_columns(shifts, s))
            for s in range(1 << len(shifts))}


def passes(rows, x):
    return all(not failed(row, x) for row in rows)


def local_trigger(rows, direction, x):
    for row in rows:
        shores = [[i for i in row if direction >> (abs(i) - 1) & 1 == side]
                  for side in (0, 1)]
        if min(map(len, shores)) == 0:
            continue
        first, second = next(side for side in shores if len(side) == 2)
        disagreement = (x >> (abs(first) - 1)) ^ (x >> (abs(second) - 1))
        if disagreement & 1 == ((first < 0) ^ (second < 0)):
            return False
    return True


def check_cell():
    n = 5
    good = [x for x in range(32) if passes(ROWS, x)]
    assert len(good) == 12
    for i, j in combinations(range(n), 2):
        assert {parity(x & (1 << i | 1 << j)) for x in good} == {0, 1}
    target = table(n, lambda x: 1 ^ parity(x & 3))
    trigger = table(n, lambda x: parity(x & 17))
    direction = 2
    found = triggers(n, ROWS, direction, target, 1, 2)
    assert trigger in found
    assert all(not (target >> x & 1) or (h >> x & 1) for h in found for x in good)
    assert all(passes(ROWS, x ^ ((h >> x & 1) * direction)) for h in found for x in good)

    original = [table(n, lambda x: failed(row, x)) for row in ROWS]
    spans = {apply_columns(original, mask): mask for mask in range(32)}
    checks = [trigger & (p ^ translated(p, direction)) for p in original]
    checks += [target ^ (trigger & target)]
    tags = [spans[v] for v in checks]

    coeff = native_coeff(ROWS, n)
    magnitudes = sorted({abs(c) for c in coeff.values()})
    def signature(x):
        return tuple(sum(c * (-1)**parity(x & w) for w, c in coeff.items() if abs(c) == j)
                     for j in magnitudes)
    assert signature(3) == (2, -4, -3)
    assert all(signature(x) != signature(3) for x in good if not target >> x & 1)
    changed = [x for x in range(32) if trigger >> x & 1 and
               sum(failed(row, x) for row in ROWS) != sum(failed(row, x ^ direction) for row in ROWS)]
    assert changed and not set(changed).intersection(good)
    print("cell", len(good), "perfect words;", len(found), "certified affine triggers;",
          "certificate row masks", tags, "off-relation loss changes", changed)


def check_multiple_triggers():
    rows = [(1, 2, 3)]
    f = table(4, lambda x: 1 ^ parity(x & 9))
    found = triggers(4, rows, 7, f, 2, 4)
    assert len(found) == 2
    for h in found:
        assert translated(h, 7) == h
        for x in range(16):
            if passes(rows, x):
                y = x ^ (7 * (h >> x & 1))
                assert passes(rows, y) and (not (f >> x & 1) or not (f >> y & 1))


def check_relabelings():
    n = 5
    cases = 0
    for perm in permutations(range(n)):
        # Each row can be complemented without changing its failure event.
        # Cover all 32 sign gauges within each of five shifts, and sample the
        # remaining permutations at one gauge apiece.
        gauges = range(32) if perm[1:] == tuple((perm[0]+i) % n for i in range(1,n)) else [13]
        for gauge in gauges:
            def rename(row, j):
                return tuple((1 if (i > 0) ^ bool(gauge >> (abs(i)-1) & 1) ^ bool(j % 2) else -1)
                             * (perm[abs(i)-1] + 1) for i in row)
            rows = [rename(row, j) for j, row in enumerate(ROWS)]
            def old(y, i):
                return (y >> perm[i] ^ gauge >> i) & 1
            target = table(n, lambda x: 1 ^ old(x, 0) ^ old(x, 1))
            expected = table(n, lambda x: old(x, 0) ^ old(x, 4))
            found = triggers(n, rows, 1 << perm[1], target, 1, 2)
            assert expected in found
            cases += 1
    print("gauged and permuted polynomial systems", cases)


def check_local():
    n = 5
    good = [x for x in range(32) if passes(ROWS, x)]
    checks = 0
    full = (1 << 32) - 1
    indicators = [table(n, lambda x: failed(row, x)) for row in ROWS]
    basis = echelon(p & mon for p in indicators for mon in products(n, n))
    for direction in range(1, 32):
        h = table(n, lambda x: local_trigger(ROWS, direction, x))
        assert translated(h, direction) == h
        for x in good:
            assert bool(h >> x & 1) == passes(ROWS, x ^ direction)
        for i, j in combinations(range(n), 2):
            pair = (1 << i) | (1 << j)
            if parity(pair & direction):
                for sign in (0, 1):
                    f = table(n, lambda x: parity(x & pair) ^ sign)
                    can_normalize = all(not (f >> x & 1) or passes(ROWS, x ^ direction) for x in good)
                    assert (residue(basis, f & (full ^ h)) == 0) == can_normalize
                    checks += 1
    print("local universal-flip checks", checks)


def check_anchored():
    for length in (4, 6, 14):
        anchor_rows = [tuple(1 + (i+j) % length for j in range(3)) for i in range(length)]
        rows = list(anchor_rows)
        anchor_word = sum(1 << i for i in range(length) if i % 2)
        word = anchor_word
        table_good = [x for x in range(32) if passes(ROWS, x) and parity(x & 3)]
        for i in range(length):
            variables = [i] + list(range(length + 4*i, length + 4*(i+1)))
            rows.extend(tuple((1 if t>0 else -1) * (1+variables[abs(t)-1]) for t in row)
                        for row in ROWS)
            extension = next(x for x in table_good if x & 1 == anchor_word >> i & 1)
            for k in range(1,5):
                word |= (extension >> k & 1) << variables[k]
        assert len(rows) == 6 * length and word.bit_length() <= 5 * length
        assert passes(rows, word)
    print("verified anchored outputs for 24, 36 and 84 distinct clauses")


if __name__ == "__main__":
    check_cell()
    check_multiple_triggers()
    check_relabelings()
    check_local()
    check_anchored()
