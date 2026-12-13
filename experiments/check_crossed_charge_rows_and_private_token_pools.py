"""Literal SAT controls, field support stress and signed injection budgets."""
from itertools import product
from math import comb

from crossed_charge_graphs_with_separate_token_pools import Cross, checked_result
from shared_integer_from_numbered_cubic_tables import totals


def deletion_counts():
    # Cancel the top-level subsets with/without the erased coordinate.
    # Count by recursive blocks instead of listing all tuples at level ten.
    counts = [1]
    for j in range(1, 11):
        counts.append(sum(comb(j, i)*counts[j-i] for i in range(1, j+1)))
        for i in range(j):
            seen = set()
            for a in range(1, 1 << j):
                if a & (1 << i):
                    continue
                b = a | (1 << i)
                assert (a.bit_count()+b.bit_count()) % 2 == 1
                assert j-a.bit_count()-1 == j-b.bit_count()
                seen.update((a, b))
            assert set(range(1, 1 << j))-seen == {1 << i}
    assert counts[6] == 4683 and counts[10] == 102247563
    print('injective signed tables by recursive counts', counts)


def exchange(p, mark):
    """A spanning tree of swaps per group suffices. Check every two-color swap."""
    costs = []
    for q in (3, 5):
        delta = (-mark-p.sign) % q
        x = p.vector(delta)
        edges = 0
        for group in p.components[q]:
            adjustment = (mark+p.sign if group is p.components[q][p.special] else 0)
            assert (sum(x[i] for i in group)+adjustment) % q == 0
            pairs = [(a, b) for a in group if x[a] for b in group if not x[b]]
            assert set(group) == {i for pair in pairs for i in pair}
            edges += len(pairs)
            for a, b in pairs:
                for pool in p.pools:
                    ones = sum(x[j] for j in pool)-(a in pool)+(b in pool)
                    costs.extend((ones, len(pool)-ones))
        assert edges >= 225*p.m
    assert min(costs) >= 59 and min(costs)-6 >= 21
    return min(costs)


def token_identity(p, mark, x):
    """Hold every printed name fixed. Reverse each pool independently."""
    ctrl = p.controls(mark, x)
    start = p.start
    for q, _, _, _, _, following in p.modules():
        assert q in (3, 5)
        start = following
    nrows = 0
    for pool, side in zip(p.pools, p.swaps, strict=True):
        left = p.banks(pool, side, start, ctrl.copy())
        # Freeze the printed rows in the first orientation. The other
        # orientation uses the very same addresses for all private gates.
        mask = p.mask[:]
        before = list(left)
        for j in pool:
            p.mask[j] *= -1
        for a, b in zip(before, p.banks(pool, 1-side, start, ctrl.copy()), strict=True):
            assert a == b
        p.mask[:] = mask
        nrows += len(before)
        start += 120*(2*len(pool)-2)
    print('identical token rows under each independent pool reversal', nrows)


def small():
    for sign in (0, 1):
        for broken in (False, True):
            p = Cross(0, sign, 706+sign, broken=broken)
            for mark in (sign, 1-sign):
                result = checked_result(p, mark)
                if broken:
                    valid = []
                    for vec in product((0, 1), repeat=14):
                        z = p.controls(mark, vec[:-1], vec[-1])
                        if all(sum(z[abs(j)] ^ int(j < 0) for j in p.inputs(q, a)) % q == 0
                               for q, a in product((3, 5), range(2))):
                            valid.append(vec)
                    assert len(valid) == (18 if mark == sign else 24)
                    v = valid[0]
                    print('broken', sign, mark, len(valid), p.score(mark, v[:-1], v[-1]))
                else:
                    assert bool(totals(13, result)) == (mark == sign)
                    if mark == sign:
                        print('intact', sign, p.score(mark, (sign,)*13))


def growing(m, sign, extra):
    p = Cross(m, sign, 8317+sign, extra=extra)
    for mark in (sign, 1-sign):
        least = exchange(p, mark)
        row = checked_result(p, mark)
        lower, upper = 15*m, 15*m+extra
        w = [z for z in totals(p.n, row) if lower <= z <= upper]
        print('eligible', least, 'interval', (lower, upper), 'totals', w)
        if mark == sign or extra == 14:
            assert len(w) == 1
            x = p.vector(13*sign if mark == sign else 14)
            assert w[0] == (p.n-sum(x) if p.flip else sum(x))
            print('complete word, variables, clauses, labels', p.score(mark, x))
            if m == 8 and mark != sign:
                token_identity(p, mark, x)
        else:
            assert not w


def dimensions():
    for m in (8, 64, 320):
        p = Cross(m, 1, m+78)
        result = checked_result(p, 0, fast=True)
        assert not any(15*m <= w <= 15*m+13 for w in totals(p.n, result))
        print('support size', p.n, 'private orientation log after global flip', len(p.pools)-1)


if __name__ == '__main__':
    deletion_counts()
    small()
    dimensions()
    growing(8, 0, 13)
    growing(8, 1, 13)
    growing(8, 1, 14)
