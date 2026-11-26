"""Check the circuit-label theorem on complete small affine relaxations."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from product_curve import mul, power


def span(rows):
    words = {0}
    for row in rows:
        words |= {word ^ row for word in words}
    return words


def basis(words):
    pivots = {}
    for word in words:
        while word:
            bit = word.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = word
                break
            word ^= pivots[bit]
    return list(pivots.values())


def bitdot(x, y):
    return (x & y).bit_count() % 2


def minimal(words):
    nonzero = sorted(set(words) - {0}, key=int.bit_count)
    result = []
    for word in nonzero:
        if not any((word & c) == c for c in result):
            result.append(word)
    return result


def pair(word, i, m):
    return ((word >> i) & 1) | (((word >> (m + i)) & 1) << 1)


def form(x, y, m):
    mask = (1 << m) - 1
    return bitdot(x & mask, y >> m) ^ bitdot(y & mask, x >> m)


def check_relaxation(m, rows, offset, counts):
    mask = (1 << m) - 1
    image = [offset ^ w for w in span(rows)]
    solutions = [w for w in image if ((w | (w >> m)) & mask) == mask]
    if not solutions:
        return
    anchor = solutions[0]
    if len(solutions) != 1 << len(basis(w ^ anchor for w in solutions)):
        return

    charts = []
    for i in range(m):
        masks = {pair(w, i, m) for w in solutions}
        g = next(a for a in (1, 2, 3) if all(bitdot(a, b) for b in masks))
        charts.append((g, next(b for b in (1, 2, 3) if b != g)))

    def chart(w):
        result = 0
        for i, (g, z) in enumerate(charts):
            value = pair(w, i, m)
            result |= (1 ^ bitdot(g, value)) << i
            result |= bitdot(z, value) << (m + i)
        return result

    origin = chart(anchor)
    assert origin & mask == 0
    z0 = origin >> m
    space = {chart(w) ^ origin for w in image}
    vspace = {(chart(w) ^ origin) >> m for w in solutions}
    assert vspace == {w >> m for w in space if (w & mask) == 0}
    wbasis = basis(space)
    gram = [sum(form(x, y, m) << i for i, y in enumerate(wbasis)) for x in wbasis]
    p, odd = divmod(len(basis(gram)), 2)
    assert not odd
    iso = basis(v << m for v in vspace)
    used = span(iso)
    for w in sorted(space):
        if w not in used and not any(form(w, v, m) for v in iso):
            iso.append(w)
            used |= {w ^ old for old in used}
    assert len(iso) == len(rows) - p
    sections = {w & mask: w >> m for w in used}
    cycles = {w for w in range(1 << m) if all(not bitdot(w, v) for v in vspace)}
    assert cycles.issuperset(sections)
    q = {c: bitdot(c, mask ^ z0 ^ z) for c, z in sections.items()}
    assert all(q[a ^ b] == q[a] ^ q[b] for a, b in combinations(q, 2))
    assert all(q[c] == 1 for c in minimal(cycles) if c in q)
    delta = m - len(rows)
    t = 1 << (delta + p + 1)
    assert all(c.bit_count() <= t for c in minimal(vspace))
    counts[delta, p] += 1


def subspaces(dimension, ambient):
    # Extend all smaller subspaces by one independent vector and deduplicate.
    spaces = {frozenset({0})}
    for _ in range(dimension):
        spaces = {
            frozenset(set(space) | {x ^ w for w in space})
            for space in spaces for x in range(1, 1 << ambient) if x not in space
        }
    return spaces


def depth_two_check():
    # Two disjoint two-site repetition codes, independent unknown columns at each site.
    m = 4
    curves = []
    for point in range(64):
        rows = [
            (1 ^ power(point, 2 * m + 1 + 2 * i), 2 ^ power(point, 2 * m + 2 + 2 * i))
            for i in range(m)
        ]
        curves.append([[0, a, b, a ^ b] for a, b in rows])
    column_pairs = list(permutations((1, 2, 3), 2))
    checks = 0
    fewest = len(curves)
    for charts in product(column_pairs, repeat=m):
        hits = 0
        for rows in curves:
            factors = []
            for i in (0, 2):
                factors.append(
                    mul(rows[i][charts[i][0]], rows[i+1][charts[i+1][0]]) ^
                    mul(rows[i][charts[i][1]], rows[i+1][charts[i+1][1]])
                )
            if all(factors):
                hits += 1
        fewest = min(fewest, hits)
        assert hits
        checks += 1
    print(f"{checks} hidden chart tuples passed the sparse depth-two curve, at least {fewest} hits per tuple")


def main():
    counts = Counter()
    total = 0
    for m in (1, 2, 3):
        for r in range(m + 1):
            for space in subspaces(r, 2 * m):
                rows = basis(space)
                unseen = set(range(1 << (2 * m)))
                while unseen:
                    offset = min(unseen)
                    unseen.difference_update(offset ^ w for w in space)
                    check_relaxation(m, rows, offset, counts)
                    total += 1
    rng = Random(20261126)
    for m in (4, 5, 6):
        for _ in range(160):
            r = rng.randrange(1, m + 1)
            rows = []
            while len(rows) < r:
                rows = basis(rows + [rng.randrange(1 << (2 * m))])
            check_relaxation(m, rows, rng.randrange(1 << (2 * m)), counts)
            total += 1
    print(f"{total} affine relaxations examined through six sites")
    print(f"{sum(counts.values())} nonempty affine witness sets passed circuit and cocircuit checks")
    print(f"{len(counts)} distinct (deficiency, half alternating rank) pairs")
    depth_two_check()


if __name__ == "__main__":
    main()
