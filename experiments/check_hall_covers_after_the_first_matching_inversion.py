"""Test the published free-matrix installation by Hall subsets and explicit vertex covers."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import isqrt

from check_first_negation_on_total_bipartite_matching import direct_sum, install


@lru_cache(maxsize=140000)
def hall_cover(n, graph):
    """Minimize |rows outside S|+|N(S)| over all row subsets, returning the actual cover."""
    full = (1 << n)-1
    rows = [(graph >> (n*i)) & full for i in range(n)]
    unions = [0]*(1 << n)
    best, best_rows, best_cols = n, full, 0
    for subset in range(1, 1 << n):
        bit = subset & -subset
        cols = unions[subset ^ bit] | rows[bit.bit_length()-1]
        unions[subset] = cols
        size = n-subset.bit_count()+cols.bit_count()
        if size < best:
            best, best_rows, best_cols = size, full ^ subset, cols
    return best, best_rows, best_cols


def covers(n, graph, rows, cols):
    mask = (1 << n)-1
    return all(rows & (1 << i) or (((graph >> (i*n)) & mask) & ~cols) == 0 for i in range(n))


def maximum_endpoints(n, graph, rank):
    """Keep all possible free shore sets from a matching of certified cover size."""
    names = range(n)
    for rs in combinations(names, rank):
        for cs in combinations(names, rank):
            if any(all(graph & (1 << (n*i+j)) for i, j in zip(rs, order)) for order in permutations(cs)):
                yield tuple(i for i in names if i not in rs), tuple(j for j in names if j not in cs)


def subset_mask(names):
    return sum(1 << v for v in names)


def lift_bits(mask, names):
    return subset_mask(v for i, v in enumerate(names) if mask & (1 << i))


def verified_fill(z, k, rank, old_rows, old_cols, rs, cs, m, y):
    """Inspect the public installation, including old cross edges and its combined cover."""
    graph = install(z, k, rs, cs, y, m)
    assert graph & z == z
    assert old_rows & subset_mask(rs) == 0 and old_cols & subset_mask(cs) == 0
    small, yrows, ycols = hall_cover(m, y)
    # Every surviving old edge is covered without using ANY of the unmatched names.
    up_rows = old_rows | lift_bits(yrows, rs[:m]) | subset_mask(rs[m:])
    up_cols = old_cols | lift_bits(ycols, cs[:m])
    asserted = k-m+small
    assert covers(k, graph, up_rows, up_cols)
    assert asserted == rank + len(rs)-m + small == up_rows.bit_count()+up_cols.bit_count()
    assert hall_cover(k, graph)[0] == asserted
    return graph


def all_small_cubes():
    counts = Counter()
    for k in (2, 3, 4):
        names = range(k)
        for z in range(1 << (k*k)):
            rank, rcover, ccover = hall_cover(k, z)
            if k-rank < 2:
                continue
            counts["eligible old graphs"] += 1
            for rs, cs in maximum_endpoints(k, z, rank):
                counts["maximum endpoint sets"] += 1
                for m in range(2, k-rank+1):
                    for a in combinations(rs, m):
                        for b in combinations(cs, m):
                            extra_r = tuple(i for i in rs if i not in a)
                            for extra_c in permutations(i for i in cs if i not in b):
                                cube = set()
                                for y in range(1 << (m*m)):
                                    graph = verified_fill(z, k, rank, rcover, ccover,
                                                          a+extra_r, b+extra_c, m, y)
                                    actual = sum(((graph >> (i*k+j)) & 1) << (x*m+w)
                                                 for x, i in enumerate(a) for w, j in enumerate(b))
                                    assert actual == y
                                    cube.add(graph)
                                    counts["free matrices"] += 1
                                assert len(cube) == 1 << (m*m)
                                counts["complete embedded cubes"] += 1
                                counts["boundary cubes"] += k-rank == m
                                counts["old edges touching just one free shore"] += sum(
                                    bool(z & (1 << (i*k+j))) and ((i in a) != (j in b))
                                    for i, j in product(names, repeat=2))
    return counts


def saturated_cross_edges():
    counts = Counter()
    m = 4
    for k in (6, 7):
        # All old edges through row 0 or column 1. The given matching is (0,0),(1,1).
        z = sum(1 << (i*k+j) for i, j in product(range(k), repeat=2) if i == 0 or j == 1)
        rank, old_rows, old_cols = hall_cover(k, z)
        assert (rank, old_rows, old_cols) == (2, 1, 2)
        rs = tuple(range(2, k))
        cs = tuple(reversed(rs))
        for y in range(1 << (m*m)):
            verified_fill(z, k, rank, old_rows, old_cols, rs, cs, m, y)
            counts["saturated cross-edge graphs"] += 1
    # Replacing "maximum" by "maximal" allows an augmenting path through old cross edges.
    assert hall_cover(2, 0b0111)[0] == 2
    assert install(0b0111, 2, (1,), (1,), 0, 1) == 0b0111
    # Rank above k-m is already too large to realize the required rank at Y=0.
    for k in range(2, 6):
        for m in range(2, k+1):
            old = sum(1 << (i*k+i) for i in range(k-m+1))
            assert hall_cover(k, old)[0] > k-m
    return counts


def is_monotone(table, inputs):
    for point in range(1 << inputs):
        if (table >> point) & 1:
            if any(not (table & (1 << (point | (1 << j)))) for j in range(inputs)):
                return False
    return True


def first_gate_cubes():
    # Two X positions and two Z positions feed this first input. Its fanout can be shared.
    m, k = 2, 3
    classes = defaultdict(Counter)
    for z in range(1 << (k*k)):
        rank, rcover, ccover = hall_cover(k, z)
        if rank not in (0, 1, 3):
            continue
        base = 3 | (((z >> 0) & 1) << 2) | (((z >> 4) & 1) << 3)
        if rank < 2:
            rs, cs = next(maximum_endpoints(k, z, rank))
        for y in range(16):
            if rank == 3:
                x, new_z = y, z
            else:
                x = 15
                new_z = verified_fill(z, k, rank, rcover, ccover, rs, cs, m, y)
            after = (x & 1) | (((x >> 3) & 1) << 1) | ((new_z & 1) << 2) | (((new_z >> 4) & 1) << 3)
            n, graph = direct_sum(((m, x), (k, new_z)))
            assert n - hall_cover(n, graph)[0] == m-hall_cover(m, y)[0]
            assert (after & base == after) if rank == 3 else (after | base == after)
            classes[rank == 3][base, after] += 1
    totals = Counter()
    for gate in range(1 << 16):
        if not is_monotone(gate, 4):
            continue
        got = []
        for positive in (True, False):
            count = 0
            needed = int(not positive)
            for (base, after), multiplicity in classes[positive].items():
                if ((gate >> base) & 1) == needed:
                    assert ((gate >> after) & 1) == needed
                    count += multiplicity
            got.append(bool(count))
            totals["decreasing-cube values" if positive else "increasing-cube values"] += count
        assert any(got)
        totals["monotone gate functions"] += 1
        totals["functions allowing both restrictions"] += all(got)
    assert totals["monotone gate functions"] == 168
    # An already negated first input can change on a downward free-matrix restriction.
    assert any((base & 1) and not (after & 1) for base, after in classes[True])
    return totals


def least_extra(s, m, t):
    """Smallest k-m such that 2s(k-m+1)^2 >= t^2 k, for 1 <= t <= s <= m."""
    lo, hi = -1, isqrt((t*t*m-1)//s)
    while hi-lo > 1:
        d = (lo+hi)//2
        if 2*s*(d+1)**2 >= t*t*(m+d):
            hi = d
        else:
            lo = d
    return hi


def side_budgets():
    counts = Counter()
    for s in (*range(2, 66), 127, 255, 1024, 1 << 35):
        m = s
        for q in range(97):
            d = least_extra(s, m, s)
            k, p = m+d, d+1
            assert 1 <= p < k and 2*p*p >= s*k
            assert d == 0 or 2*d*d < s*(k-1)
            assert d*d < s*m
            assert 2*m <= 7*(1 << q)*s
            if m <= 500:
                assert d == next(t for t in range(m+1) if 2*(t+1)**2 >= s*(m+t))
                counts["direct minimal widths"] += 1
            m += k
            counts["finite recurrence levels"] += 1
    # With m=1 the threshold is p=k, outside Rao's strict hypothesis.
    assert all(k-1+1 == k for k in range(1, 32))
    return counts


def deficiency_budgets():
    counts = Counter()
    for b in (*range(5, 129), 511, 4096):
        samples = {1, max(1, b//8), min(b//2, b-4), b-4, *range(2, min(b-3, 15))}
        for gap in sorted(samples):
            t = 2*(b-gap)//7
            s = gap+t
            assert 1 <= t <= min(t+1, s-1) < s
            m = s
            for q in range(18):
                a = least_extra(s, m, t)
                k, p = m+a, a+1
                assert p < k and 2*s*p*p >= t*t*k
                assert a == 0 or 2*s*a*a < t*t*(k-1)
                assert s*a*a < t*t*m
                assert 2*m <= (1 << q)*(2*gap+7*t) <= (1 << q)*2*b
                if m <= 130:
                    assert a == next(j for j in range(m+1) if 2*s*(j+1)**2 >= t*t*(m+j))
                    counts["enumerated gap price minima"] += 1
                m += k
                counts["gap-preserving recurrence levels"] += 1
    # If the free side is smaller than the required deficiency, the reduced cube has no NO input.
    for m in range(1, 4):
        for y in range(1 << (m*m)):
            assert m-hall_cover(m, y)[0] < m+1
            counts["vacuous gap controls"] += 1
    return counts


def fixed_shore_negative_support():
    """Check the fixed named-shore restriction of the cover distribution in Rao section 3."""
    counts = Counter()
    for k in range(2, 7):
        for p in range(1, k):
            for size in (p-1, p):
                for centers in combinations(range(2*k), size):
                    left = {v for v in centers if v < k}
                    right = {v-k for v in centers if v >= k}
                    graph = sum(1 << (k*i+j) for i, j in product(range(k), repeat=2)
                                if i in left or j in right)
                    assert hall_cover(k, graph)[0] == size
                    counts["strictly negative fixed-shore covers" if size < p
                           else "rank-p boundary covers"] += 1
    return counts


if __name__ == "__main__":
    for check in (all_small_cubes, saturated_cross_edges, first_gate_cubes,
                  side_budgets, deficiency_budgets, fixed_shore_negative_support):
        print(check.__name__, dict(check()), flush=True)
