"""A proper subrelation blocks unique full-support projection at one prime.

On each parity of the diagonal list, verify that any interval meeting
three owners of one graph has such a proper relation. Only original
numbering (and block moves past complete symbols) is claimed.
"""
from collections import Counter
from itertools import groupby, permutations, product

from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from two_injections_for_growing_cubic_charge_demands import Injections
from check_the_same_integer_on_two_numbered_charge_graphs import relabel


def tags(ordered_clauses, start, parity):
    """Positions 3,5,6 of a negative clause express products of two bits."""
    seen = {}
    for j, row in enumerate(ordered_clauses):
        assert all(i < 0 for i in row)
        a, b, c = sorted(map(abs, row))
        for k, u in ((3, (b, c)), (5, (a, c)), (6, (a, b))):
            i = start+7*j+k
            if i % 2 == parity:
                if u in seen:
                    return seen[u], i
                seen[u] = i
    raise AssertionError('no repeated tag')


def all_orders(q):
    count = 0
    for order in permutations(range(3)):
        for signs in product((1, -1), repeat=3):
            rows = [tuple(-(q*block+v+1) for block, v in zip(order, z))
                    for z in product(range(q), repeat=3)
                    if sum(a*b for a, b in zip(z, signs)) % q]
            for parity in (0, 1):
                x, y = tags(rows, 0, parity)
                assert x < y
                count += 1
    print('all port, divergence and record parity combinations', q, count)


def certify(p, jump, q):
    ren = relabel(p, jump)
    # A module is one edge, one shifted symbol (including its gates)
    # or one site of the conservation table. Split into maximal consecutive
    # single-owner runs. Every such run contains a complete module.
    columns = sorted((abs(ren[i]), owner) for i, owner in enumerate(p.owner)
                     if owner and owner[0] == q)
    checks = [(i, owner) for i, owner in enumerate(p.where) if owner and owner[0] == q]
    vgroups = {min(g): g for (field, _), g in (p.real | p.shift).items() if field == q}
    heads = {min(abs(ren[i]) for i in g) for g in vgroups.values()}
    intervals = Counter()
    for parity in (0, 1):
        for family, runs in enumerate((columns, checks)):
            for _, run in groupby(enumerate(runs),
                                  key=lambda s: (s[1][0]-s[0], s[1][1])):
                points = [i for _, (i, _) in run]
                a, b = points[0], points[-1]
                assert points == list(range(a, b+1))
                if family == 0:
                    assert any(j in heads and j+q-1 <= b for j in points)
                    intervals['one-hot'] += 1
                    continue
                row = p.rows[a]
                offset = 2*p.n+7*a
                if 3 in row:
                    assert all(abs(i) >= 3 for i in row)
                    # Padding variable is first in sorted order. The
                    # four settings with padding one occupy 3 through 6.
                    assert tuple(sorted(0 if i == 3 else int(i < 0)
                                        for i in row)) == (0, 1, 1)
                    assert any((offset+j) % 2 == parity for j in range(3, 7))
                    intervals['fixed'] += 1
                else:
                    rows = p.rows[a:a+q*q*(q-1)]
                    assert a+len(rows) <= b+1
                    i, j = tags(rows, offset, parity)
                    assert offset <= i < j < offset+7*len(rows)
                    intervals['duplicate'] += 1
        # Any stride crossing from variables into clauses contains the
        # first clause record of its parity. All three bits are fixed.
        assert set(map(abs, p.rows[0])) == {3, 4, 5}
    print('modules checked by maximal runs', p.L, jump, q, dict(intervals))


if __name__ == '__main__':
    for prime in (3, 5):
        all_orders(prime)
    for k in (0, 1):
        for input_program, move in ((Demands(k), 0), (Demands(k, spread=14), 0),
                                    (Injections(k), 0), (Injections(k), 147+173*k)):
            for prime in (3, 5):
                certify(input_program, move, prime)
