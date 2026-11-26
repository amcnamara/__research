"""Check switch-space saturation, the one possible missing output, and exact gluing."""
from itertools import combinations, product
from random import Random


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return list(pivots.values())


def span(rows):
    result = {0}
    for row in rows:
        result |= {a ^ row for a in result}
    return result


def add(s, t):
    return {a ^ b for a in s for b in t}


def intersect(sets):
    first, *rest = sets
    return set(first).intersection(*rest)


def block_tests(rng):
    counts = [0, 0, 0, 0]
    for _ in range(1200):
        ambient = rng.randrange(2, 7)
        m = rng.randrange(1, 6)
        blocks = []
        for i in range(m):
            raw = rng.sample(range(1 << ambient), rng.randrange(1, min(5, 1 << ambient) + 1))
            blocks.append({x ^ raw[0] for x in raw})
        V = span(set().union(*blocks))
        rank = len(basis(V))
        # Small exhaustive transversal oracle, independent of the Rado min formula.
        lists = [sorted(s) for s in blocks]
        switch_spaces = {frozenset(span(choice)) for choice in product(*lists)}
        size = max(map(len, switch_spaces))
        max_spaces = [s for s in switch_spaces if len(s) == size]
        nu = size.bit_length() - 1
        period = intersect(max_spaces)
        costs = []
        for mask in range(1 << m):
            vectors = [v for i, s in enumerate(blocks) if mask & (1 << i) for v in s]
            costs.append((m - mask.bit_count() + len(basis(vectors)), mask))
        minimizer = max((mask for cost, mask in costs if cost == min(costs)[0]), key=int.bit_count)
        selected = [s for i, s in enumerate(blocks) if minimizer & (1 << i)]
        assert nu == min(costs)[0]
        actual = {0}
        for s in selected:
            actual = add(actual, s)
        assert actual == period
        actual = {0}
        for s in blocks:
            actual = add(actual, s)
        assert add(actual, period) == actual
        if nu == rank:
            assert actual == V
            counts[0] += 1
        if nu == rank - 1:
            # All hyperplanes through the original anchors need not have a
            # common rejected coset, so choose independent normals only.
            candidate = set(V)
            old = set(V)
            for flat in max_spaces:
                new = old & flat
                if new != old:
                    candidate -= flat
                    old = new
            assert old == period and len(candidate) == len(period)
            assert V - candidate <= actual
            assert (V - actual) in (set(), candidate)
            counts[1 + bool(V - actual)] += 1
        counts[3] += bool(len(period) > 1 and nu < rank)
    return counts


def gluing_tests(rng):
    counts = [0, 0, 0]
    for _ in range(1800):
        spaces = [span(rng.sample(range(32), rng.randrange(2, 6))) for _ in range(2)]
        common = spaces[0] & spaces[1]
        if len(common) < 2:
            continue
        offsets = [rng.randrange(32) for _ in spaces]
        points = [{v ^ a for v in s} for s, a in zip(spaces, offsets)]
        holes = [rng.choice(sorted(s)) for s in points]
        total = add(*points)
        for mask in range(4):
            reduced = [s - ({h} if mask & (1 << i) else set()) for i, (s, h) in enumerate(zip(points, holes))]
            actual = add(*reduced)
            if len(common) == 2 and mask == 3:
                wanted = holes[0] ^ holes[1] ^ next(v for v in common if v)
                assert total - actual == {wanted}
                counts[0] += 1
            else:
                assert actual == total
                counts[1 + (len(common) > 2)] += 1
    return counts


def failures():
    e = 1
    columns = set(range(1, 8))
    joined = (columns - {e}) | {v << 3 for v in columns - {e}} | {e ^ (e << 3)}
    stats = []
    for r, cols in [(3, columns), (6, joined)]:
        vecs = list(cols)
        rank_checks = 0
        for k in range(len(vecs)):
            for subset in combinations(vecs, k):
                assert k <= 2 * len(basis(subset))
                rank_checks += 1
        codimension_two = []
        for p in range(1 << r):
            for q in range(1 << r):
                missed = {v for v in cols if not ((p & v).bit_count() % 2 or (q & v).bit_count() % 2)}
                assert missed
                if len(missed) == 1:
                    codimension_two.extend(missed)
        assert set(codimension_two) == cols
        stats.append((rank_checks, 4 ** r))
    return stats


if __name__ == '__main__':
    rng = Random(521)
    print('saturated, one-defect full, one-defect missing, proper periods:', block_tests(rng))
    print('one-point holes, rank-one full, larger-overlap full:', gluing_tests(rng))
    print('strict rank and map checks:', failures())
