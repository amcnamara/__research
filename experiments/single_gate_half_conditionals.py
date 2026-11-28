"""Test the raw-block factorization for both half clamps on a nonlinear incidence source."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

from interior_selector_marginal import IDENTITY, W, bridge, mul, private


def fixture():
    # Central bits 0,1,2 feed five ports. Integers in clauses are signed one-based literals.
    owners = (0, 1, 2, 0, 1)
    clauses = [(4, -5, 6), (7, 8, 8)]
    for j, original in enumerate(owners):
        x, y = original+1, j+4
        clauses.extend(((-x, y, y), (x, -y, -y)))
    n = 3+len(owners)
    count = n+len(clauses)
    packets = [("pin", (v,), (v+1,)) for v in range(n)]
    packets.extend(("gate", (n+i,), clause) for i, clause in enumerate(clauses))
    packets.extend(("reward", (v,), ()) for v in range(count))
    packets.extend(("equal", (v, (v+1) % count), ()) for v in range(count))
    packets.append(("probe", (0,), ()))
    return n, count, packets


@lru_cache(None)
def matrix(kind, selectors, literals):
    t = selectors[0]
    if kind == "pin":
        options = [(t or not literals[0],)]
    elif kind == "reward":
        options = [(1,), (t,)]
    elif kind == "probe":
        options = [(t,)]
    elif kind == "equal":
        u = selectors[1]
        options = [(not t or u, not u or t)]
    else:
        a, b, c = literals
        options = []
        for gate in (0, 1):
            row = (t, 1-a, gate)
            options.append(tuple(row != (i, j, 1-(i & j)) for i, j in product((0, 1), repeat=2))
                           + (not gate or b or c,))
    terms = []
    for control in options:
        result = IDENTITY
        for j, value in enumerate(control):
            if j:
                result = mul(result, bridge(1))
            result = mul(result, private(value, probe=kind == "probe"))
        terms.append(result)
    return tuple(tuple(sum(t[i][j] for t in terms) for j in range(3)) for i in range(3))


def trace_term(packets, count, raw, phase, support):
    # All-ones boundaries break the contraction into open runs. Directly sum each run.
    mats = []
    for kind, selectors, literals in packets:
        vals = tuple((raw >> (abs(i)-1) & 1) ^ (i < 0) for i in literals)
        mats.append(matrix(kind, tuple(phase ^ (v in support) for v in selectors), vals))
    closed = next(j for j in range(len(packets)) if count+j not in support)
    total, left = 1, [1, 1, 1]
    for offset in range(1, len(packets)+1):
        j = (closed+offset) % len(packets)
        mat = mats[j]
        right = [sum(left[a]*mat[a][b] for a in range(3)) for b in range(3)]
        if count+j not in support:
            total *= sum(right)*(W-1)
            left = [1, 1, 1]
        else:
            shift = int(packets[j][0] == "probe")
            left = [3*right[(b+shift) % 3] for b in range(3)]
    return total


def half_check(n, count, packets, free_blocks, pin_bits):
    vertex_count = count+len(packets)
    block_scopes = [set() for _ in free_blocks]
    packet_scopes = []
    for j, (_, selectors, literals) in enumerate(packets):
        scope = set(selectors) | {count+j, count+(j-1) % len(packets)}
        packet_scopes.append(scope)
        reads = {abs(i)-1 for i in literals}
        touched = [k for k, block in enumerate(free_blocks) if reads & block]
        assert len(touched) <= 1
        for k in touched:
            block_scopes[k].update(scope)
    neighbors = [set() for _ in range(vertex_count)]
    for scope in packet_scopes+block_scopes:
        for v in scope:
            neighbors[v].update(scope-{v})
    assert max(map(len, neighbors)) <= 58
    free_mask = sum(1 << bit for block in free_blocks for bit in block)
    words = [x for x in range(1 << n) if x & ~free_mask == pin_bits]
    rng = Random(free_mask)
    shapes = []
    for size in (1, 2, 3):
        for _ in range(3):
            start = rng.randrange(vertex_count)
            group = {start}
            while len(group) < size:
                group.add(rng.choice(sorted(set.union(*(neighbors[v] for v in group))-group)))
            far = set(range(vertex_count))-group-set.union(*(neighbors[v] for v in group))
            shapes.append((frozenset(group), frozenset([rng.choice(sorted(far))])))
    shapes.append((frozenset([count+len(packets)-1]),
                   frozenset([next(v for v in range(count)
                                   if v not in neighbors[-1])])))
    factorizations = decorations = 0
    for phase in (0, 1):
        @lru_cache(None)
        def table(support):
            return {x: trace_term(packets, count, x, phase, support) for x in words}

        empty = frozenset()
        reference = sum(table(empty).values())
        for first, second in shapes:
            both = first | second
            assert sum(table(both).values())*reference == (
                sum(table(first).values())*sum(table(second).values()))
            factorizations += 1
            touched = set.union(set(), *(b for b, scope in zip(free_blocks, block_scopes)
                                         if scope & both))
            touched_mask = sum(1 << bit for bit in touched)
            marg = {}
            for x, weight in table(both).items():
                key = x & touched_mask
                marg[key] = marg.get(key, 0)+weight
            scores = {key: table(both)[key | pin_bits] for key in marg}
            for key in marg:
                assert Fraction(marg[key], sum(marg.values())) == Fraction(scores[key], sum(scores.values()))
                decorations += 1
            assert Fraction(sum(scores.values()), sum(table(empty)[key | pin_bits] for key in marg)) == (
                Fraction(sum(marg.values()), reference))
    return factorizations, decorations


if __name__ == "__main__":
    n, count, packets = fixture()
    cases = [(tuple(map(set, ((3, 4, 5), (6, 7)))), 0b101),
             (({4, 5}, {6, 7}), 0b1101),
             (({0}, {1}, {2}), 0b11010000),
             (({1}, {2}), 0b11010001)]
    totals = [half_check(n, count, packets, blocks, pins) for blocks, pins in cases]
    factors, draws = map(sum, zip(*totals))
    assert 176*64 < 12288 < 2**14
    assert Fraction(195, 12288) / (1-Fraction(176, 12288))**2 < 1
    assert prod((64**2, Fraction(1, 2**28), 2**6)) == Fraction(1, 1024)
    print(f"Verified {factors} component factorizations and activity ratios, plus {draws} "
          "normalized raw decoration weights at both clamps, both phases and added pins.")
