"""Price actual imperfect fibers on signed cyclic windows and on the 31+31 omitted-site test."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from random import Random

from check_one_exterior_parity_per_lifted_pivot import omissions_with_one_basis_error
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from conditional_implication_moments import solve_gf2
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from one_exterior_parity_per_lifted_pivot import StarChecks
from rounding_imperfect_whole_star_fibers import BinaryFiber, basis_profile, construct, native_word


def window_banks(sites, start, price):
    """The planted word alternates around an odd cycle, with one equal adjacent pair."""
    window = [sites[(start + j) % len(sites)] for j in range(60)]
    plant = {v: (v - sites[0]) % 2 for v in window}
    active = []
    used = 0
    for a, b in zip(window[:30:2], window[1:30:2]):
        if plant[a] != plant[b]:
            active.extend((a, b) if used < price else (-a, -b))
            used += 1
        else:
            active.extend((a, -b))
    assert used >= price
    passive = []
    leftover = []
    for bit in (0, 1):
        same = [v for v in window[30:] if plant[v] == bit]
        if len(same) % 2:
            leftover.append(same.pop())
        passive.extend(same)
    if leftover:
        a, b = leftover
        passive.extend((a, -b))
    # The displayed whole-star syndrome is zero at either constant exterior.
    if sum(v < 0 for v in active + passive) % 2 == 0:
        passive[-1] = -passive[-1]
    assert sum(v < 0 for v in active + passive) % 2 == 1
    return active, passive


def cyclic_cells(n, price, *, cells=1, repeats=1, disputed=False):
    if n < 61 or gcd(n, 60) != 1 or not 1 <= price <= 14:
        raise ValueError("use an odd length coprime to 60 and a price from 1 to 14")
    if (cells > 1 and repeats < 2) or (disputed and repeats < 3):
        raise ValueError("retain local window copies and a strict majority at disputed scopes")
    stars = []
    groups = [tuple(range(1 + n*j, 1 + n*(j+1))) for j in range(cells)]
    for j, names in enumerate(groups):
        for start in range(n):
            active, passive = window_banks(names, start, price)
            for copy in range(repeats):
                if cells > 1 and start == copy == 0:
                    _, other = window_banks(groups[(j+1) % cells], 0, price)
                else:
                    other = passive
                if disputed and start == 1 and copy == repeats-1:
                    # This intact window has exactly one opposite passive pair at its end.
                    assert other[-1] < 0
                    other = other[:-1] + [-other[-1]]
                star = active + other
                stars.extend((star, [-v for v in star]))
    return ordinary_rows(list(enumerate(stars)))


def check_omissions():
    rows = omissions_with_one_basis_error()
    checks = StarChecks(rows)
    center, basis = basis_profile(checks, consensus=False)
    fiber = BinaryFiber(checks, center)
    assert len(basis) == 60 and len(fiber.clauses) == 13018 and len(rows) == 26040
    assert checks.perfect_word(checks.errors(center)) is None
    for flags in product((0, 1), repeat=2):
        word, cost = fiber.from_flags(dict(zip(sorted(fiber.neighbors), flags)))
        assert literal_score(rows, word) == cost == 210
    word, cost, predicted = fiber.round_flags()
    assert cost == predicted == literal_score(rows, word) == 210
    majority, _, _, _, _ = construct(rows)
    assert literal_score(rows, majority) < 3*len(rows)/32
    return len(rows), len(basis), len(fiber.clauses), cost


def small_residuals():
    rng = Random(43170)
    tests = 0
    for _ in range(12):
        rows = []
        for p, (left, right) in enumerate(product(combinations(range(1, 4), 2),
                                                  combinations(range(4, 7), 2)), 10):
            for lit, pair in ((p, left), (-p, right)):
                rows.append((lit, *(v if rng.randrange(2) else -v for v in pair)))
        checks = StarChecks(rows, half=1)
        for bits in product((0, 1), repeat=4):
            changed = [p for p, bit in zip(checks.basis, bits) if bit]
            center, _ = basis_profile(checks, consensus=False, changed=changed)
            fiber = BinaryFiber(checks, center)
            costs = []
            for a, b in product((0, 1), repeat=2):
                flags = dict(zip(sorted(-g for g in checks.model.sites), (a, b)))
                word, cost = fiber.from_flags(flags)
                assert cost == literal_score(rows, word)
                costs.append(cost)
                tests += 1
            word, cost, mean = fiber.round_flags()
            assert mean == Fraction(sum(costs), 4) and min(costs) <= cost <= mean
            assert checks.errors(word) == checks.errors(center)
    return tests


def prices():
    results = []
    for n, price, cells, repeats, dispute in ((61, 1, 1, 1, False), (67, 5, 1, 3, True),
                                             (61, 6, 1, 3, True), (71, 14, 1, 1, False),
                                             (61, 5, 3, 3, True), (67, 14, 3, 3, True)):
        rows = cyclic_cells(n, price, cells=cells, repeats=repeats, disputed=dispute)
        checks = StarChecks(rows)
        assert len(checks.model.sites) == cells and len(checks.basis) == cells*(n-1)
        assert set(Counter(v for _, a, b in rows for v in (a, b)).values()) == {60*repeats}
        center, basis = basis_profile(checks)
        planted = {v: (v-1) % n % 2 for v in checks.names}
        planted.update(dict.fromkeys(checks.model.pivots, 0))
        assert literal_score(rows, planted) == 0
        even = sum(sum(planted[abs(v)] ^ (v < 0) for v in row) % 2 == 0 for row in rows)
        assert even <= cells*(60*repeats + 2)
        assert sum(checks.errors(center).values()) == 2*cells*int(dispute)
        all_rhs = solve_gf2((m, checks.target[p]) for p, m in checks.masks.items())
        assert (all_rhs is None) == dispute
        assert checks.perfect_word(checks.errors(center)) is None
        fiber = BinaryFiber(checks, center)
        scores = []
        for flags in product((0, 1), repeat=cells):
            word, cost = fiber.from_flags(dict(zip(sorted(-g for g in checks.model.sites), flags)))
            assert cost == literal_score(rows, word)
            scores.append(cost)
        if cells == 1:
            assert set(scores) == {n*repeats*price}
        else:
            assert min(scores) >= cells*(n*repeats-1)*price
        word, cost, mean = fiber.round_flags()
        assert mean == Fraction(sum(scores), len(scores)) and literal_score(rows, word) == cost
        assert all((32*v < 3*len(rows)) == (price <= 5) for v in scores)
        if cells > 1 and price == 14:
            for p in basis[::17]:
                changed, _ = basis_profile(checks, changed=(p,))
                altered = BinaryFiber(checks, changed)
                for flags in product((0, 1), repeat=cells):
                    _, cost = altered.from_flags(dict(zip(sorted(-g for g in checks.model.sites), flags)))
                    assert cost >= (cells-1)*(n*repeats-1)*price > 3*len(rows)/32
        results.append((n, price, cells, len(rows), even, min(scores), max(scores)))
    return results


def hidden():
    rng = Random(85211)
    result = []
    for n, price, repeats, disputed in ((61, 5, 1, False), (61, 6, 3, True)):
        rows = cyclic_cells(n, price, repeats=repeats, disputed=disputed)
        expected = price*n*repeats
        for decorated in (False, True):
            _, _, blocks = print_native(rows, decorated)
            received, _ = transformed([row for block in blocks for row in block], rng)
            del blocks
            word, cost, mean, _, basis = native_word(received)
            assert cost == mean == expected == literal_score(received, word)
            assert len(basis) == n-1
            result.append((price, len(received), cost))
    return result


if __name__ == "__main__":
    print("Omission rows, basis rank, binary clauses and positive optimum", check_omissions())
    print("Exact original and binary scores over small fibers", small_residuals())
    print("Cyclic sizes, prices, cells, rows, planted even triples and fiber extrema", prices())
    print("Hidden cyclic prices, microscopic row counts and verified losses", hidden())
