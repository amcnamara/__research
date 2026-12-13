"""Check the unfiltered scalar sweeps and the finite signed partition model."""
from functools import lru_cache
from itertools import product
from random import Random

from rigid_site_groups_from_changes_of_a_real_total import probe_groups, raw_values
from recover_token_rows_from_a_simple_conflict_neighborhood import neighborhoods
from signs_and_capacities_from_overlapping_token_lists import align, lists_and_constraints
from two_neighborhoods_for_anonymous_demand_capacity import intersections


def exact():
    count = interior = 0
    for opposite, extra in product((0, 1), (0, 1)):
        ids = tuple(range(2+extra))
        words = tuple((x, x ^ opposite)+(1,)*extra for x in (0, 1))
        tables = {ids: words}

        @lru_cache(None)
        def maximum(w):
            nonlocal count, interior
            count += 1
            gram = list(raw_values(tables, len(ids), ids, w))
            actual = {sum(a*b for a, b in zip(word, w)) for word in words}
            assert gram == list(range(min(actual), max(actual)+1))
            interior += int(set(gram) != actual)
            if w == (-1, 2) and opposite:
                print('all integers vs actual', gram, sorted(actual))
            return max(gram)
        stats = {}
        assert probe_groups(ids, maximum, stats) == (((0, 1), (1, opposite)),)
        assert stats['slack'] == extra
        print('Gram, bits, polarity, calls', len(ids), opposite, stats)
    print('distinct maxima and extra interiors', count, interior)


def compare(got, correct):
    def canon(gs):
        return {frozenset(i for i, _ in group): dict(group) for group in gs}
    a, b = canon(got), canon(correct)
    assert set(a) == set(b)
    assert all(len({a[g][i] ^ b[g][i] for i in g}) == 1 for g in a)


def small():
    total = calls = 0
    for lengths in [(2,), (4,), (2, 2), (4, 2)]:
        n = sum(lengths)+2
        ids = tuple(range(n))
        for signs in product(range(2), repeat=n):
            hidden = []
            start = 0
            for size in lengths:
                hidden.append(tuple((j, signs[j]) for j in range(start, start+size)))
                start += size
            states = [x for x in product(range(2), repeat=n)
                      if all(sum(x[j] == s for j, s in g)*2 == len(g) for g in hidden)]
            for seed in range(2):
                order = Random(seed).sample(ids, n)
                def maximum(w):
                    return max(sum(x[i]*c for i, c in zip(order, w)) for x in states)
                log = {}
                got = probe_groups(order, maximum, log)
                compare(got, hidden)
                assert log['calls'] <= 6*n*n
                total += 1
                calls += log['calls']
    print('exhaustive pool controls, maxima', total, calls)


def bridge(n=133):
    """Exactly the active leaf conflicts of two opposing rows with one extra edge."""
    active = {i: divmod(i, n) for i in range(2*n)}
    arcs = {2*i+1: {2*j for j in active if i != j and i//n == j//n} for i in active}
    arcs[1].add(2*(n+1))
    arcs[2*(n+1)+1].add(0)
    assert not lists_and_constraints(arcs, active, None)
    for finder in (neighborhoods, intersections):
        rows = finder(arcs, active, None)
        assert len(rows) == 2
        assert {frozenset(y for _, y in row) for row in rows} == {
            frozenset(range(n)), frozenset(range(n,2*n))}
        # Add untouched rows on the two other independent pools. Each
        # duplicated token row gives the same relative signs in align.
        orientation = [tuple((i, active[v][0]) for i, v in row) for row in rows]
        for start in [n, n+120]:
            orientation.extend(tuple((i, s) for i in range(start, start+120)) for s in (0,1))
        groups = align(n+240, orientation)
        assert [len(g) for g in groups] == [n,120,120]
        print('one bridge before deletions', finder.__name__, list(map(len, groups)))


if __name__ == '__main__':
    exact()
    small()
    bridge()
