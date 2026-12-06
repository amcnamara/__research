"""Check actual old incidence costs, rank-one repair fibers and the three repetition floors."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import networkx as nx

from odd_right_labels_for_conditioned_folded_sat_queries import (
    SharedRightCharacters, bounded_incompatibility_seed, local_word, odd_representation,
)
from odd_sat_prices_on_multiply_signed_scopes import (
    LOG_THREE_HI, equally_incompatible_cycles, incompatible_counts, mixed_price_interval,
    quarter_scope_word,
)
from optimized_pivot_prices_for_odd_sat_characters import (
    CUTOFF, EXPONENT_STEP, LEVELS, minority_word, price_error, quiet_fraction_at, reference_price,
)


def hard_blocks(copies):
    """Four jointly allowed corners at each core, with one all-positive external row per site."""
    blocks = 5*copies
    rows = []
    for block in range(blocks):
        scope = tuple(range(3*block+1, 3*block+4))
        for hole in (1, 2, 3, 4):
            rows.append(tuple(-v if hole & (1 << j) else v for j, v in enumerate(scope)))
    for j in range(5):
        for i in range(3*copies):
            site = 3*copies*j+i+1
            rows.append((site, 3*blocks+i+1, 3*blocks+3*copies+(i+j) % (3*copies)+1))
    return rows


def old_tables():
    fibers = Counter()
    for selected in combinations(range(8), 3):
        denominator = len(selected)
        largest = sum(max(Counter((y >> j) & 1 for y in selected).values()) for j in range(3))
        squared = sum(n*n for j in range(3) for n in Counter((y >> j) & 1 for y in selected).values())
        fibers[F(largest, 3*denominator), F(squared, 3*denominator**2)] += 1
    assert fibers == {(F(7, 9), F(19, 27)): 24, (F(2, 3), F(5, 9)): 32}
    found = Counter()
    for n in range(1, 6):
        for holes in combinations(range(8), n):
            allowed = set(range(8))-set(holes)
            if n == 3:
                assert any(v ^ 7 in allowed for v in allowed)
            for v in range(8):
                selected = odd_representation(allowed, v)
                if n <= 2 or v in allowed:
                    assert selected and all(y in allowed for y in selected)
                if selected:
                    assert all(sum((y >> j) & 1 for y in selected) % 2 == (v >> j) & 1 for j in range(3))
                    found[n, len(selected)] += 1
    return dict(fibers), sum(found.values())


def numerical_floors():
    assert 1 << 1_584_962 < 3**1_000_000 < 1 << 1_584_963
    plain = F(101, 800)*((LOG_THREE_HI*113_800_000_000/4+1)/EXPONENT_STEP+3)/LEVELS
    assert plain < F(3, 32)
    results = []
    for u, precision in ((148_300_000_000, 2**25), (148_400_000_000, 2**40)):
        a_max = F(u, 4)
        quiet = quiet_fraction_at(LOG_THREE_HI*a_max)
        error = price_error(10**10, a_max, log_upper=LOG_THREE_HI, epsilon=F(1, precision),
                            acquired=precision == 2**40)
        bound = reference_price(quiet)+error
        assert bound < CUTOFF
        results.append((u, precision, float(bound)))
    a = 38_000_000_000
    simple = mixed_price_interval(a, 0)
    multiple = mixed_price_interval(0, a)
    assert simple[1] < F(27489, 10000) < CUTOFF < F(28167, 10000) < multiple[0]
    return float(plain), results, [tuple(map(float, pair)) for pair in (simple, multiple)]


def test_old_sources():
    rng = Random(893421)
    cases = rows_checked = 0
    for n in (5, 7, 11, 24):
        for marked in (0, 1, n-1, n+1, 2*n):
            unsigned = None
            for multi in (False, True):
                rows = equally_incompatible_cycles(n, marked, multiple=multi)
                supports = [tuple(map(abs, row)) for row in rows]
                if unsigned is not None:
                    assert supports == unsigned
                unsigned = supports
                assert set(Counter(v for scope in supports for v in scope).values()) == {5}
                graph = nx.Graph()
                graph.add_edges_from((a, v) for a, *pair in supports for v in pair)
                assert nx.is_connected(graph)
                assert all(any(lit > 0 for lit in row) for row in rows)
                for center in (minority_word(rows), minority_word(set(rows))):
                    assert set(center.values()) == {0}
                    assert incompatible_counts(rows, center) == ((0, 2*marked) if multi else (2*marked, 0))
                word = quarter_scope_word(rows)
                assert 4*sum(incompatible_counts(rows, word)) <= len(rows)
                cases += 1
                rows_checked += len(rows)

    before_after = []
    for copies in (1, 2, 9):
        rows = hard_blocks(copies)
        assert set(Counter(abs(v) for row in rows for v in row).values()) == {5}
        old = bounded_incompatibility_seed(rows)
        assert set(old.values()) == {0} and incompatible_counts(rows, old) == (15*copies, 0)
        result = quarter_scope_word(rows)
        assert incompatible_counts(rows, result) == (0, 0)
        before_after.append((len(rows), 15*copies, 0))
    # Degree-five double, triple and four-hole supports with random forbidden corners in hidden gauges.
    for copies in (1, 2, 4):
        template = hard_blocks(copies)
        for _ in range(80):
            rows = [tuple(abs(v)*(-1 if rng.getrandbits(1) else 1) for v in row) for row in template]
            rng.shuffle(rows)
            result = quarter_scope_word(rows)
            chart = SharedRightCharacters(rows, result)
            assert not chart.patched
            paid = sum(local_word(tuple(sorted(map(abs, row))), result) not in
                       chart.allowed[tuple(sorted(map(abs, row)))] for row in rows)
            assert 4*paid <= len(rows)
            cases += 1
            rows_checked += len(rows)
    return cases, rows_checked, before_after


if __name__ == "__main__":
    print("Five-hole local tables, projection fibers and attainable point tests", old_tables())
    print("Coarse fixed loss, complete optimized floors and matched simple/mixed intervals", numerical_floors())
    print("Actual signed inputs, checked occurrences and old/new incompatible masses", test_old_sources())
