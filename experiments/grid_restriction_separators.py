"""Exact checks of tagged and untagged binary restrictions."""

from itertools import combinations, product
from random import Random


def grid(n, edges, s, copies):
    aux = [(a, b) for u, v in edges for a, b in ((u, v), (v, u)) for _ in range(copies)]
    terms = set()
    for i, j in product(range(s), repeat=2):
        for v in range(n):
            terms.add(((v, 0, i), (v, 0, j), ("p", v, i, j)))
        for offset, (a, b) in enumerate(aux, start=n):
            for coord in range(2):
                terms.add(((offset, coord, i), (offset, coord, j), ("p", offset, i, j)))
            terms.add(((a, 0, i), (offset, 0, j), ("o", offset, i, j)))
            terms.add(((offset, 1, i), (b, 0, j), ("i", offset, i, j)))
    return aux, terms


def two_copy_restriction(n, source, target, s, copies):
    source_aux, source_terms = grid(n, source, s, copies)
    target_aux, target_terms = grid(n, target, s, copies)

    def star_bijection(side):
        result = {}
        for v in range(n):
            left = [i for i, ends in enumerate(source_aux, n) if ends[side] == v]
            right = [i for i, ends in enumerate(target_aux, n) if ends[side] == v]
            assert len(left) == len(right)
            result.update(zip(left, right))
        return result

    outgoing = star_bijection(0)
    incoming = star_bijection(1)
    images = {t for t in source_terms if t[-1][0] == "p"}  # First copy.
    for x, y, (kind, aux, i, j) in source_terms:             # Second copy.
        if kind == "p":
            continue
        # These are single maps on X and Y, not chosen afresh for each term.
        xx = (incoming[x[0]], 1, x[2]) if x[0] >= n else x
        yy = (outgoing[y[0]], 0, y[2]) if y[0] >= n else y
        zz = (kind, (outgoing if kind == "o" else incoming)[aux], i, j)
        images.symmetric_difference_update([(xx, yy, zz)])
    assert images == target_terms
    return len(images)


def maxcut(n, edges):
    return max(sum((bits >> a ^ bits >> b) & 1 for a, b in edges)
               for bits in range(1 << n))


def check_graphs():
    prism = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5),
             (0, 3), (1, 4), (2, 5)]
    bip = list(product(range(3), range(3, 6)))
    assert [maxcut(6, g) for g in (prism, bip)] == [7, 9]
    rng = Random(57721)
    tested = 0
    terms = 0
    for graph, other in [(prism, bip), (bip, prism)]:
        for s, copies in [(1, 1), (2, 2), (6, 1)]:
            for _ in range(3):
                perm = list(range(6))
                rng.shuffle(perm)
                permuted = [(perm[a], perm[b]) for a, b in other]
                terms += two_copy_restriction(6, graph, permuted, s, copies)
                tested += 1
    return tested, terms


def basis(vectors):
    pivots = {}
    for v in vectors:
        for i in sorted(pivots, reverse=True):
            if v >> i & 1:
                v ^= pivots[i]
        if not v:
            continue
        pivot = v.bit_length()-1
        for i, old in list(pivots.items()):
            if old >> pivot & 1:
                pivots[i] = old ^ v
        pivots[pivot] = v
    return tuple(v for _, v in sorted(pivots.items()))


def all_masks(n, d):
    return [sum(1 << k for k in positions)
            for w in range(d+1) for positions in combinations(range(n), w)]


def tag_image(src, a, b, f):
    """Two tensor slots of orders one and two on the same binary space."""
    cols = [(f >> (b*i)) & ((1 << b)-1) for i in range(a)]
    res = 0
    for i in range(a):
        if src >> i & 1:
            res ^= cols[i]
        for j in range(a):
            if src >> (a+a*i+j) & 1:
                for x in range(b):
                    if cols[i] >> x & 1:
                        res ^= cols[j] << (b+b*x)
    return res


def profile(src, a, b, sparse):
    masks = all_masks(a*b, 2) if sparse else range(1 << (a*b))
    return basis(tag_image(src, a, b, f) for f in masks)


def check_profiles():
    rng = Random(14142)
    tests = []
    for a in (1, 2, 3):
        width = a+a*a
        inputs = list(range(1 << width)) if a < 3 else [rng.randrange(1 << width) for _ in range(36)]
        for src in inputs:
            small = profile(src, a, 2, True)
            assert small == profile(src, a, 2, False)
            large = profile(src, a, 3, True)
            assert large == profile(src, a, 3, False)
            tests.append((small, large))
    checks = 0
    for first, second in product(tests, repeat=2):
        assert (basis(first[0]+second[0]) == first[0]) == (basis(first[1]+second[1]) == first[1])
        checks += 1
    return len(tests), checks


def check_public():
    rng = Random(17321)
    # Two trilinear tag tables and one repeated-X slot (X,X,Y,Z).
    # Check contractions on all coordinate triples against arbitrary output vectors.
    trials = 0
    for _ in range(100):
        h = 3
        words = [(0, 1, 2), (0, 1, 2), (0, 0, 1, 2)]
        tags = [[rng.randrange(2) for _ in range(1 << len(word))] for word in words]
        T = rng.randrange(256)
        columns = []
        for index, ijk in enumerate(product(range(2), repeat=3)):
            value = T >> index & 1
            for v, (tag, word) in enumerate(zip(tags, words), 1):
                slot = 0
                for sort in word:
                    slot = 2*slot + ijk[sort]
                value |= tag[slot] << v
            columns.append(value)
        possible = None
        for weight in range(1, h+2):
            for choice in combinations(range(8), weight):
                value = 0
                for i in choice:
                    value ^= columns[i]
                if value == 1:
                    possible = choice
                    break
            if possible is not None:
                break
        main = sum((col & 1) << i for i, col in enumerate(columns))
        rows = [sum(((col >> j)&1) << i for i, col in enumerate(columns)) for j in range(1, h+1)]
        assert (possible is not None) == (main not in basis(rows) and basis([*rows, main]) != basis(rows))
        if possible is None:
            continue
        # Verify full target tensor coefficients after applying the rank-one maps.
        u = [rng.randrange(1, 4) for _ in range(3)]
        for j, word in enumerate([(0, 1, 2), *words]):
            for target in product(range(2), repeat=len(word)):
                img = 0
                for i in possible:
                    term = columns[i] >> j & 1
                    for sort, coord in zip(word, target):
                        term &= u[sort] >> coord & 1
                    img ^= term
                expected = int(j == 0 and all(u[sort] >> coord & 1 for sort, coord in zip(word, target)))
                assert img == expected
        trials += 1
    return trials


if __name__ == "__main__":
    print("two-copy graph restrictions and transported terms:", check_graphs())
    print("tag tuples and profile inclusions:", check_profiles())
    print("tag-neutral placements:", check_public())
