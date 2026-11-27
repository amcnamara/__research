"""Exact guard-tree histograms on square and signed-triangle native blocks."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def reduce_word(x, pivots):
    for p, row in sorted(pivots.items(), reverse=True):
        if (x >> p) & 1:
            x ^= row
    return x


def basis(rows):
    out = {}
    for x in rows:
        x = reduce_word(x, out)
        if x:
            out[x.bit_length() - 1] = x
    return out


def space(rows):
    values = [0]
    for row in basis(rows).values():
        values += [row ^ x for x in values]
    return set(values)


def intersection(rows, outside):
    pivots, vectors = {}, []
    for original in basis(rows).values():
        residue, representative = reduce_word(original, outside), original
        while residue:
            p = residue.bit_length() - 1
            if p not in pivots:
                pivots[p] = residue, representative
                break
            r, v = pivots[p]
            residue, representative = residue ^ r, representative ^ v
        else:
            vectors.append(representative)
    return space(vectors)


def used_rows(guard, b, raw):
    for j, k, t, _, _ in guard:
        if b ^ t:
            yield (1 << j) ^ (1 << k)
        elif raw:
            yield 1 << j
            yield 1 << k


def loss(block, b, local, raw):
    _, _, t, g, h = block
    left = b ^ t
    first, second = (local & 1) ^ g, (local >> 1) ^ h
    return int(left + first + second == 2) if raw else left * (first ^ second)


def leaf_coefficient(i, guard, b, freq, raw, base, pins):
    # The right pairs within one color form a matching.
    value = Fraction(1)
    rem = freq
    for e, block in enumerate(guard):
        j, k, _, _, _ = block
        sub = (freq >> j & 1) + 2 * (freq >> k & 1)
        rem &= ~((1 << j) | (1 << k))
        weight = 0
        for loc in range(4):
            if any((loc & mask).bit_count() % 2 != bit for mask, bit in pins.get((i, e), ())):
                continue
            sign = -1 if (sub & loc).bit_count() % 2 else 1
            weight += sign * base ** loss(block, b, loc, raw)
        value *= Fraction(weight, 4)
    return value if not rem else Fraction(0)


def leaves(tree):
    if isinstance(tree, int):
        return {tree}
    return leaves(tree[0]) | leaves(tree[1])


def histogram(guards, n_right, tree, raw, fixed=None, pins=None):
    fixed, pins = fixed or {}, pins or {}
    base = 2 ** (len(guards) + n_right) + 1
    widths = []

    def rec(node):
        inside = leaves(node)
        outside = basis(row for i, guard in enumerate(guards) if i not in inside
                        for b in (0, 1) for row in used_rows(guard, b, raw))
        if isinstance(node, int):
            guard = guards[node]
            union = set.union(*(intersection(used_rows(guard, b, raw), outside) for b in (0, 1)))
            vals = {c: sum(leaf_coefficient(node, guard, b, c, raw, base, pins)
                           for b in fixed.get(node, (0, 1))) for c in union}
        else:
            u, a = rec(node[0])
            v, b = rec(node[1])
            union, vals = set(), Counter()
            for c, h in product(u, v):
                f = c ^ h
                if not reduce_word(f, outside):
                    union.add(f)
                    vals[f] += a[c] * b[h]
        widths.append(len(union))
        return union, vals

    frequency, root = rec(tree)
    assert frequency == {0}
    packed = root[0] * 2 ** n_right
    assert packed.denominator == 1
    packed = int(packed)
    hist = Counter()
    for t in range(sum(map(len, guards)) + 1):
        packed, digit = divmod(packed, base)
        if digit:
            hist[t] = digit
    assert not packed
    return hist, max(widths)


def brute(guards, n_right, raw, fixed=None, pins=None):
    fixed, pins = fixed or {}, pins or {}
    result = Counter()
    for bits in product(*(fixed.get(i, (0, 1)) for i in range(len(guards)))):
        for word in range(1 << n_right):
            cost, valid = 0, True
            for i, guard in enumerate(guards):
                for e, block in enumerate(guard):
                    j, k, _, _, _ = block
                    local = (word >> j & 1) + 2 * (word >> k & 1)
                    valid &= all((local & mask).bit_count() % 2 == bit
                                 for mask, bit in pins.get((i, e), ()))
                    cost += loss(block, bits[i], local, raw)
            if valid:
                result[cost] += 1
    return result


def square(stepped, flip):
    return [[(0, 1, 0, 0, flip[0]), (2, 3, stepped, 0, flip[1])],
            [(0, 2, 0, 0, flip[2]), (1, 3, stepped, 0, flip[3])]]


def finite_cases():
    rng = Random(302)
    count = 0
    for sense in (0, 1):
        for signs in product((0, 1), repeat=4):
            guards = square(sense, signs)
            for raw in (False, True):
                res, width = histogram(guards, 4, (0, 1), raw)
                assert res == brute(guards, 4, raw)
                if not raw:
                    assert width == (1 if sense else 2)
                count += 1
    for _ in range(18):
        guards = []
        for i in range(3):
            sites = list(range(5))
            rng.shuffle(sites)
            guards.append([(sites[j], sites[j + 1], rng.randrange(2), rng.randrange(2), rng.randrange(2))
                           for j in (0, 2)])
        for raw, tree in product((False, True), ((0, (1, 2)), ((0, 1), 2))):
            fixed = {0: (1,)}
            pins = {}
            for e, (_, _, t, _, _) in enumerate(guards[0]):
                if 1 ^ t:
                    pins[0, e] = [(3, rng.randrange(2))]
                elif raw:
                    pins[0, e] = [(1, rng.randrange(2))]
            for f, p in (({}, {}), (fixed, pins)):
                assert histogram(guards, 5, tree, raw, f, p)[0] == brute(guards, 5, raw, f, p)
                count += 1
    return count


def triangle_control():
    # Each of the eight assignments to three guards activates one entire
    # negative triangle. Other triangles are opened by that assignment.
    guards = [[], [], []]
    expected = Counter()
    for index, target in enumerate(product((0, 1), repeat=3)):
        for i in range(3):
            guards[i].append((3 * index + i, 3 * index + (i + 1) % 3,
                              1 ^ target[i], 0, int(i == 2)))
    for bits in product((0, 1), repeat=3):
        counts = Counter({0: 1})
        for t in range(8):
            local = Counter()
            for y in range(8):
                score = 0
                for i in range(3):
                    p = ((y >> i) & 1) + 2 * ((y >> ((i + 1) % 3)) & 1)
                    score += loss(guards[i][t], bits[i], p, False)
                local[score] += 1
            combined = Counter()
            for x, cx in counts.items():
                for z, cz in local.items():
                    combined[x + z] += cx * cz
            counts = combined
        expected.update(counts)
    got, width = histogram(guards, 24, (0, (1, 2)), False)
    assert got == expected and min(got) == 1 and sum(got.values()) == 1 << 27
    return width, got[1]


def check_ranks():
    # Exact evaluation of all columns of the normalized crossing functions
    # on the independent crossing-square parity bits.
    edges = ((0, 1), (1, 2), (1, 3), (2, 3), (3, 4))
    checks = 0
    for subset in range(32):
        inside = lambda i: bool(subset & (1 << i))
        boundary = [u if inside(u) else v for u, v in edges if inside(u) != inside(v)]
        guards = sorted(set(boundary))
        rows = []
        for b in range(1 << len(guards)):
            row = 0
            for right in range(1 << len(boundary)):
                if all(not (b >> guards.index(u) & right >> k & 1) for k, u in enumerate(boundary)):
                    row |= 1 << right
            rows.append(row)
        # Full row rank in characteristic two implies full rational rank for
        # these integer evaluation vectors (an odd minor is nonzero).
        assert len(basis(rows)) == 2 ** len(guards)
        checks += 1
    return checks


if __name__ == "__main__":
    histograms = finite_cases()
    width, solutions = triangle_control()
    cuts = check_ranks()
    print(f"{histograms} exact raw/gated histograms and pinned counts; {cuts} square-cut ranks")
    print(f"eight negative triangles: gated optimum 1, {solutions:,} minimizing words, "
          f"largest character list {width}")
