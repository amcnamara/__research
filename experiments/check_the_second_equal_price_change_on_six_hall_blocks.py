"""Same-price continuations on a terminal six-pair Hall restriction.

No full-lattice search. The six starting reports need a separate argument.
"""

from itertools import combinations, permutations, product

from check_the_price_gap_on_six_free_hall_blocks import (
    COST, FAVORITE, MASK, WORDS, common, host, lift, native, reach, relaxed, submasks,
)


BITS = (1, 2)
INDICES = frozenset(range(6))


def check_patterns(rows):
    rows = sorted(set(rows))
    axes = range(len(rows[0]))
    assert all(sum(x[i] == b for x in rows) >= 3 for i, b in product(axes, BITS))
    assert all(len({(x[i], x[j]) for x in rows}) == 4 for i, j in combinations(axes, 2))
    # Departures from any cheap orientation form one component with
    # at least two representatives per position and sign.
    for o in product(BITS, repeat=len(axes)):
        active = set(rows)-{o}
        links = [{x for x in active if x[i] != o[i]} for i in axes]
        assert all(a & b for a, b in combinations(links, 2))
        assert set.union(*links) == active
        assert all(sum(x[i] == b for x in active) >= 2 for i, b in product(axes, BITS))


def lost(x, w):
    return {y for y in submasks(x) if COST[y] == COST[x] and w not in WORDS[y]}


def local():
    # Challenge every four-set on the intersection and every ordered
    # choice of two aligned holes, allowing transposition.
    pairs = count = 0
    for i, j in permutations(range(9), 2):
        if i//3 != j//3 and i % 3 != j % 3:
            continue
        a, b = 511 ^ (1 << i), 511 ^ (1 << j)
        assert COST[a] == COST[b] == COST[a & b] == 4
        assert common(a).isdisjoint(common(b))
        pairs += 1
        for w in WORDS[a & b]:
            assert lost(a, w) or lost(b, w)
            count += 1
    assert (pairs, count) == (36, 252)
    print("Aligned orderings, local tests including surplus", pairs, count)


def continuations():
    assert lost(510, 46) == {502, 446} and lost(509, 54) == {493, 381}
    assert all(y in reach(y)[0] for y in (502, 446, 493, 381))
    sides = []
    for c in BITS:
        for g in sorted(lost(MASK[c], FAVORITE[3-c])):
            cap = set()
            for rest in product(BITS, repeat=5):
                k, w = relaxed((c, *rest))
                if k - int(FAVORITE[w] not in WORDS[g]) <= 1:
                    cap.add(rest)
            if c == 1:
                assert cap == {u for u in product(BITS, repeat=5) if u.count(1) <= 2}
                assert len(cap) == 16
                assert all(len({tuple(u[j] for j in t) for u in cap}) == 7
                           for t in combinations(range(5), 3))
                check_patterns(cap)
            else:
                assert not cap
            sides.append((MASK[c], g, len(cap)))
    print("Initial puncture, retained-price restriction, capped binary points", sides)

    # All choices of distinguished coordinate and the orientation of
    # each pair. Other five positions are exchangeable in this rule.
    cases = 0
    for i, phase in product(range(6), product((0, 1), repeat=6)):
        for g in lost(MASK[1+phase[i]], FAVORITE[2-phase[i]]):
            low = set()
            for x in product(BITS, repeat=6):
                if x[i] != 1+phase[i]:
                    continue
                u = [3-b if p else b for b, p in zip(x, phase, strict=True)]
                first = u.pop(i)
                k, w = relaxed((first, *u))
                name = FAVORITE[3-w if phase[i] else w]
                if k - int(name not in WORDS[g]) <= 1:
                    low.add(x[:i]+x[i+1:])
            assert len(low) == 16
            check_patterns(low)
            cases += 1
    assert cases == 768
    print("Permuted distinguished bit, signs and physical loss choices", cases)


def split(t):
    return frozenset((t, INDICES-t))


def partitions():
    triples = [frozenset(t) for t in combinations(INDICES, 3)]
    partitions = {split(t) for t in triples}
    assert len(partitions) == 10
    corners = set(product(BITS, repeat=3))
    for omitted in corners:
        check_patterns(corners-{omitted})
    tested = 0
    for t in triples:
        # The two opposite triples independently admit at least two
        # high patterns. Even the least variation yields five neighbors.
        for left, right in product(combinations(corners, 2), repeat=2):
            r = INDICES-t
            a = {i for i, x, y in zip(sorted(t), *left, strict=True) if x != y}
            b = {i for i, x, y in zip(sorted(r), *right, strict=True) if x != y}
            around = {split(t)} | {split(t-{i} | {j})
                                     for i, j in product(t, r) if i in a or j in b}
            assert around <= partitions and len(around) >= 6
            tested += 1
    # For each possible common tag, a triple avoiding it and each
    # possible varying coordinate, find the crossing triple.
    crosses = 0
    for i in INDICES:
        for t in triples:
            if i in t:
                continue
            for v in t:
                other = (INDICES-t-{i}) | {v}
                assert len(other) == 3 and i not in other and t & other == {v}
                # The assignment on the other triple is arbitrary.
                for x in corners:
                    fixed = dict(zip(sorted(other), x, strict=True))
                    for p, q in combinations(corners, 2):
                        flips = [dict(zip(sorted(t), z, strict=True)) for z in (p, q)]
                        if flips[0][v] != flips[1][v]:
                            assert any(z[v] == fixed[v] for z in flips)
                            crosses += 1
    assert (tested, crosses) == (15680, 23040)
    print("Two disjoint high pairs, compatible singleton intersections", tested, crosses)


def printed():
    # The second word after the lost cell is a legal example only.
    # Every possible continuation faces the same strict charge.
    permit = host([3]*6)
    _, a = relaxed((1, 2, 2, 2, 2, 2))
    assert a == 2
    for g in (502, 446):
        before = (510, 509, 509, 509, 509, 509)
        after = (g, *before[1:])
        first = lift(18, 0, 3, FAVORITE[a])
        second = lift(18, 0, 3, FAVORITE[1])
        native([(before, first), (after, second)], side=18, permission=permit)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    local()
    continuations()
    partitions()
    printed()
