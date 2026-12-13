"""Residual Hall product checked with omitted vertex covers and whole tag arrays.

No local five-set is fixed. The two constructive controls use actual nine-sets
on all 2,401 inputs. Set --controls to run only those and the price/axis tests.
"""
import argparse
from collections import Counter
from hashlib import file_digest
from itertools import combinations, permutations, product
import os
from pathlib import Path
from subprocess import DEVNULL, run
from tempfile import TemporaryDirectory

from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat

R = range(4)
FULL = 65535


def cells(rows, cols):
    return sum(1 << (4*i+j) for i in rows for j in cols)


def rectangles(a, b):
    return {cells(i, j) for i in combinations(R, a) for j in combinations(R, b)}


# Here a set bit always denotes a missing permission.
SINGLE = [1, 16, 256]
LINE = sorted(x for x in rectangles(1, 2) | rectangles(2, 1) |
              rectangles(1, 3) | rectangles(3, 1) if x & 273)
SQUARE = sorted(x for x in rectangles(2, 2) if x & 273)
AXIS = SINGLE + LINE + SQUARE
PAIRS = list(product(AXIS, repeat=2))
PERMS = [cells([0], [p[0]]) | cells([1], [p[1]]) |
         cells([2], [p[2]]) | cells([3], [p[3]]) for p in permutations(R)]
REPORT = {cells([i for i in R if i in s], [j for j in R if 4+j in s]): s
          for s in combinations(range(8), 5)}


def floor(p):
    x, y = p
    return 12 + (x in SINGLE) + (y in SINGLE) + int(x in LINE or y in LINE)


def local_test():
    assert len(REPORT) == 56 and all(any(not s & ~w for s in squares_or_lines())
                                    for w in REPORT)
    v = [0]*(FULL+1)
    alive = 0
    for holes in reversed(range(FULL+1)):
        perms = [q for q in PERMS if q & holes == q]
        allowed = [w for w in REPORT if not w & holes]
        assert bool(perms) != bool(allowed)
        if allowed:
            alive += 1
            # Price >= k iff every word loses a required position with
            # continuation price >= k-1. Compute the boundary by threshold.
            danger = 0
            for k in range(16-holes.bit_count(), 0, -1):
                danger |= sum(1 << i for i in range(16)
                              if not holes >> i & 1 and v[holes | 1 << i] == k-1)
                if all(danger & w for w in allowed):
                    v[holes] = k
                    break
    assert alive == 27713 and v[0] == 8
    assert [x for x in AXIS if v[x] == 7] == SINGLE
    assert all(v[x] == 6 for x in LINE + SQUARE)
    assert Counter(map(floor, PAIRS)) == {12: 324, 13: 1900, 14: 177}
    # Challenge a surviving tagged reply on each of the three cheap punctures.
    # Forced to keep it after each aligned deletion, no local reply survives all.
    assert not any(all(not word & d for d in LINE if d.bit_count() == 2)
                   for word in REPORT)
    # Every legal companion report has an invalidating deletion priced >= v-1.
    # At price 0 this is vacuous because there are no reports.
    for holes, value in enumerate(v):
        if value:
            good = sum(1 << i for i in range(16)
                       if not holes >> i & 1 and v[holes | 1 << i] >= value-1)
            assert all(w & good for w in REPORT if not holes & w)
    print('Positive masks, single/double/triple/square counts', alive,
          Counter(x.bit_count() for x in AXIS))


def squares_or_lines():
    # All transports of the common three cells, separate for each axis.
    return rectangles(1, 3) | rectangles(3, 1)


def extend(side, word):
    """Names 0..3,4..7 in A, 8..11,12..15 in B. B-rows to A-cols full."""
    chosen = {i+8*side for i in REPORT[word]}
    return chosen | (set(range(8, 12)) if side == 0 else set(range(4, 8)))


def legal(names, p):
    if len(names) != 9 or min(names) < 0 or max(names) >= 16:
        return False
    for i in names:
        for j in names:
            if i % 8 >= 4 or j % 8 < 4:
                continue
            if i // 8 < j // 8 or (i // 8 == j // 8 and
                                  p[i//8] >> (4*(i % 4) + j % 4) & 1):
                return False
    return True


def neighbors():
    down = {x: [z for z in AXIS if not x & ~z] for x in AXIS}
    graph = {p: {p} for p in PAIRS}
    for x, y in PAIRS:
        for q in product(down[x], down[y]):
            graph[x, y].add(q)
            graph[q].add((x, y))
    assert sum(len(s)-1 for s in graph.values()) == 2*32568
    return graph


def exclusions(level):
    return [(i, s) for i in range(2) for s in SQUARE
            if all(level[(x, s) if i else (s, x)] == 13 for x in SINGLE)]


def controls():
    graph = neighbors()
    for i in range(2):
        level = {p: 15 if p[i] in SINGLE else 14 for p in PAIRS}
        assert not exclusions(level)
        local = {p: {q for q in graph[p] if level[p] == level[q]} for p in PAIRS}
        checks = 0
        for p, near in local.items():
            assert floor(p) <= level[p] <= 15
            assert all(level[q] <= level[p] for q in graph[p]
                       if p[0] & ~q[0] == p[1] & ~q[1] == 0)
            hole = 0
            for q in near:
                hole |= q[i]
            names = extend(i, next(w for w in REPORT if not w & hole))
            assert all(legal(names, q) for q in near)
            checks += len(near)
        # Keep the actual 2,077-point subface even on both steps of the walk.
        two = {r for q in local[273, 273] if floor(q) > 12
               for r in local[q] if floor(r) > 12}
        for j in range(2):
            union = 0
            for q in two:
                union |= q[j]
            assert any(not m & ~union for m in PERMS)
        assert not any(all(legal(set(w), p) for p in two)
                       for w in combinations(range(16), 9))
        # If only one orientation of the 36 clauses survives, assign one
        # common omitted cover for each line, allowing all returns.
        level.update((p, 13) for p in PAIRS if p[i] in SQUARE)
        assert set(exclusions(level)) == {(i, s) for s in SQUARE}
        table = {}
        for p in PAIRS:
            x = p[i]
            forbids = x
            if x in LINE:
                forbids = next(f for f in rectangles(4, 1) | rectangles(1, 4)
                               if not x & ~f)
            table[p] = extend(i, min(w for w in REPORT if not w & forbids))
            assert floor(p) <= level[p] <= 15 and legal(table[p], p)
        for p in PAIRS:
            for q in graph[p]:
                if not (p[0] & ~q[0] or p[1] & ~q[1]):
                    assert level[q] + int(table[q] != table[p]) <= level[p]
        print('Fixed block, neighborhood checks, two steps, one-sided violations',
              i, checks, len(two), len(exclusions(level)))


def independent_cover_formula():
    """No label or block symmetry reduction. Use only axis covers for equality."""
    clauses = [(1,)]
    count = 1

    def var():
        nonlocal count
        count += 1
        return count

    def add(*lits):
        if 1 not in lits:
            clauses.append(tuple(t for t in lits if t != -1))

    order = sorted(AXIS, reverse=True)
    retained = [p for p in product(order, repeat=2) if floor(p) > 12]
    assert len(retained) == 2077
    step = {x: [y for y in AXIS if x != y and not x & ~y and
                not any(x != z and z != y and not x & ~z and not z & ~y for z in AXIS)]
            for x in AXIS}
    levels, labels = {}, {}
    for p in retained:
        x, y = p
        u = var() if floor(p) == 13 else -1
        v = -1 if x in SINGLE and y in SINGLE else var()
        levels[p] = [-1, u, v, 1]  # level at most k, k = 12,...,15
        add(-u, v)
        cover = [var() for _ in range(8)]
        side = var()
        labels[p] = [*cover, side]
        for j in range(16):
            for holes, escape in zip(p, (side, -side)):
                if holes >> j & 1:
                    add(escape, cover[j//4], cover[4+j%4])
        for four in combinations(cover, 4):
            add(*(-a for a in four))

        # At level <= k the same report must cover all additional holes
        # at a descendant priced at least k, even several covers away.
        for k in (13, 14):
            if k < floor(p):
                continue
            for i, escape in enumerate((side, -side)):
                for desc in order:
                    child = (x, desc) if i else (desc, y)
                    if p[i] & ~desc or floor(child) < k:
                        continue
                    for bit in range(16):
                        if (desc ^ p[i]) >> bit & 1:
                            add(-levels[p][k-12], escape, cover[bit//4], cover[4+bit%4])

    for p in retained:
        x, y = p
        for q in [(z, y) for z in step[x]] + [(x, z) for z in step[y]]:
            if q not in levels:
                continue
            for up, down in zip(levels[p], levels[q]):
                add(-up, down)
            for high, low in zip(levels[p][1:], levels[q]):
                if high != -1 and low != 1:
                    for a, b in zip(labels[p], labels[q]):
                        add(-high, low, -a, b)
                        add(-high, low, a, -b)
    for s in SQUARE:
        for i in (0, 1):
            add(*(-levels[(r, s) if i else (s, r)][1] for r in SINGLE))
    assert (count, len(clauses)) == (22662, 556629)
    return count, clauses


def digest(path):
    with path.open('rb') as f:
        return file_digest(f, 'sha256').hexdigest()


def certify():
    n, clauses = independent_cover_formula()
    solver = os.environ.get('CADICAL', str(
        Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical'))
    with TemporaryDirectory() as d:
        source, proof = Path(d)/'cover.cnf', Path(d)/'cover.lrat'
        with source.open('w') as f:
            print('p cnf', n, len(clauses), file=f)
            for c in clauses:
                print(*c, 0, file=f)
        print('Direct cover, clauses, hash', n, len(clauses), digest(source))
        assert digest(source) == '0f786e9677fff658669f9c3c64c1062fbca01bd82400b5daa56e1566eb1f7f6e'
        status = run([solver, '--plain', '--lrat', '--no-binary', source, proof], stdout=DEVNULL)
        assert status.returncode == 20
        with proof.open() as stream:
            result = verify_positive_lrat(clauses, stream)
        print('Independent additions, hints, proof hash', *result, digest(proof))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions to check each local permission and RUP step.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    local_test()
    controls()
    if not args.controls:
        certify()
