"""Exact continuation profiles and a comparison to linearizing every polar."""

from itertools import combinations, product
from random import Random

from conditioning_ordered_guards_on_shared_directions import (
    solve, basis, cover, key, reduce_mask)
from readout_frontier import guard, basis_insert, moments
from two_affine_guards_and_a_single_readout import legal, profile, indices
from check_two_affine_guards_and_a_single_readout import ordinary, random_rows


def towers(depth, broken):
    # Each block of four is two towers with two choices per tower.
    tip = 4*depth
    modes = [5 << tip, 6 << tip]
    t = 1 << (tip+3)
    rows = []
    for i in range(depth):
        for j, lane in product(range(2), repeat=2):
            if broken and i == depth-2:
                g = 1 << (4*(i+1) + 2*j + 1-lane)
                mode = modes[(i+1) % 2]
            else:
                g = (1 << (tip+4+j)) if i == depth-1 else 3 << (4*(i+1) + 2*j)
                mode = modes[i % 2]
            rows.append([(g, 0), (g ^ mode, lane)])
    return rows + [[(t, 0)] for _ in range(3)] + [[], [], []], modes


def tower_word(d, j, a, b, start):
    tip = 4*d
    return ((a + 2*b + 8 + (16 << j)) << tip) | sum(
        1 << (4*i + 2*j + (a, b)[i % 2]) for i in range(start, d))


def local_toggle(d, rows):
    # At every original flag, two parallel differences of equal length
    # and direction must give distinct activation differences.
    for i in range(4*d):
        level, column = divmod(i, 4)
        tower, lane = divmod(column, 2)
        observed = []
        for phase in (0, 1):
            modes = [0, 0]
            modes[level % 2] = phase
            y = tower_word(d, tower, *modes, start=level+1)
            j = (4*(level+1)+2*tower) if level+1 < d else 4*d+4+tower
            x = y ^ (1 << j)
            assert legal(x, rows) and legal(y, rows)
            assert x & ((2 << i)-1) == y & ((2 << i)-1) == 0
            observed.append(all(guard(y, a) for a in rows[i]) ^
                            all(guard(x, a) for a in rows[i]))
        assert observed[lane] and not observed[1-lane]


def polar_rank(d, rows):
    # Every selected coordinate toggle is the difference of two PINNED
    # solutions, hence is in the direction space of their actual affine hull.
    directions = {}
    for j, start, lane in product(range(2), range(1, d), range(2)):
        z = tower_word(d, 1-j, lane, lane, 0)
        y = tower_word(d, j, lane, lane, start) | z
        x = y ^ (1 << (4*start+2*j+lane))
        assert legal(x, rows) and legal(y, rows)
        assert guard(x, (15, 0)) and guard(y, (15, 0))
        assert basis_insert(directions, x ^ y)
    assert len(directions) == 4*(d-1)
    planes = []
    for j, level in product(range(2), range(1, d-1, 2)):
        i = 4*level + 2*j
        planes.append((1 << i, rows[i][0][0]))
    restriction = {}
    for x, y in planes:
        for z in (x, y):
            col = sum(((v & z).bit_count() % 2) << t for t, v in enumerate(directions.values()))
            assert basis_insert(restriction, col)
    return len(planes)


def towers_check():
    for d in (4, 9, 48):
        rows, modes = towers(d, False)
        w, h = profile(rows)
        assert (w[0], h[0]) == (d+1, d)
        assert solve(rows, [(15, 0)], 1) == 'outside'
        space = cover(rows, 2)
        assert len(space) == 2 and all(not reduce_mask(m, space) for m in modes)
        assert all(reduce_mask(m, space) for row in rows[:4*d] for m, _ in row)
        local_toggle(d, rows)
        cost = polar_rank(d, rows)
        sizes = []
        words = basis(rows, 1, 2, lambda i, live, masks, xs:
                      sizes.append((len(xs), len(masks)*(1 << len(live)))))
        assert any(guard(x, (15, 0)) and legal(x, rows) for x in words)
        for a, b in product(range(2), repeat=2):
            direct = tower_word(d, 0, a, b, 0)
            assert legal(direct, rows) and guard(direct, (15, 0))
            if d == 4:
                got = solve(rows, [(15, 0), (modes[0], 1-a), (modes[1], 1-b)], 2)
                assert isinstance(got, int)
        broken, _ = towers(d, True)
        assert solve(broken, [(15, 0)], 2) is None
        print('depth, bits, weight, shared rank, polar floor, max saved, max columns',
              d, len(rows), w[0], len(space), cost, *map(max, zip(*sizes)))


def min_rank(rows):
    # Exhaust all choices, independent of the first-miss plane algorithm.
    domains = [(r[0][0], r[1][0], r[0][0] ^ r[1][0]) for r in rows if len(r) == 2]
    best = len(domains)
    for selection in product(*domains):
        b = {}
        for x in selection:
            basis_insert(b, x)
        best = min(best, len(b))
    return best


def small_check():
    rand = Random(1908123)
    visited = 0
    proof_counts = 0
    for n in range(3, 7):
        for _ in range(8):
            rows = random_rows(rand, n)
            rank = min_rank(rows)
            space = cover(rows, rank)
            assert len(space) == rank
            assert not rank or cover(rows, rank-1) is None
            for k in (1, 2):
                def audit(i, live, masks, words):
                    nonlocal visited
                    visited += 1
                    assert all(legal(x, rows) for x in words)
                    b = {}
                    for x in words:
                        assert basis_insert(b.setdefault(key(live, x), {}), moments(x, masks))
                    for y in range(1 << (n-i)):
                        x = y << i
                        if legal(x, rows):
                            assert not basis_insert(b.setdefault(key(live, x), {}), moments(x, masks))
                hits = basis(rows, k, rank, audit)
                if k+rank <= 4:
                    bit, pc = ordinary(rows, 1+k+rank)
                    # All visible products in the independent initial chart.
                    hidden = [j for j in range(n) if not (1 << j) in space]
                    columns = []
                    for size in range(k+1):
                        for s in combinations(hidden, size):
                            for subset in range(1 << rank):
                                poly = {sum(1 << u for u in s)}
                                for j, mask in enumerate(space.values()):
                                    if subset >> j & 1:
                                        new = set()
                                        for old, u in product(poly, indices(mask)):
                                            new.symmetric_difference_update([old | 1 << u])
                                        poly = new
                                columns.append(sum(bit(tuple(indices(t))) for t in poly))
                    extra = dict(pc)
                    newdim = sum(basis_insert(extra, row) for row in columns)
                    assert newdim == len(hits)
                    proof_counts += 1
    print('32 exact minimum ranks, verified suffix and ordinary PC spans', visited, proof_counts)


if __name__ == '__main__':
    small_check()
    towers_check()
