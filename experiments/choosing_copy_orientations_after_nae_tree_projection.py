"""Exact projection and rank-one terminal controls for signed ternary NAE."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

from which_terminal_tables_survive_symmetric_rank_two_elimination import reconstructed


def passes(row, bits):
    return len({bits[abs(lit)] ^ (lit < 0) for lit in row}) == 2


def project(rows, extra_kept=()):
    occurrences = defaultdict(list)
    for i, row in enumerate(rows):
        assert len(row) >= 3 and len({abs(lit) for lit in row}) == len(row)
        for lit in row:
            occurrences[abs(lit)].append((i, lit))
    kept = set(extra_kept) | {v for v, loc in occurrences.items() if len(loc) >= 3}
    graph = [[] for _ in rows]
    for v, loc in occurrences.items():
        if v in kept or len(loc) == 1:
            continue
        (i, a), (j, b) = loc
        graph[i].append((j, v, (a < 0) == (b < 0)))
        graph[j].append((i, v, (a < 0) == (b < 0)))

    visited = set()
    components = []
    constraints = []
    for root in range(len(rows)):
        if root in visited:
            continue
        visited.add(root)
        order = [root]
        flips = {root: False}
        parent = {}
        for i in order:
            for j, var, switch in graph[i]:
                if j not in visited:
                    visited.add(j)
                    order.append(j)
                    parent[j] = (i, var)
                    flips[j] = flips[i] ^ switch
        pending = {i: tuple(-a if flips[i] else a for a in rows[i]) for i in order}
        trace = []
        for j in reversed(order[1:]):
            i, var = parent[j]
            left, right = pending[i], pending.pop(j)
            assert (var in left and -var in right) or (-var in left and var in right)
            trace.append((var, left, right))
            pending[i] = tuple(a for a in left + right if abs(a) != var)
        wide = pending[root]
        assert len(wide) >= len(order) + 2
        free = {abs(v) for v in wide} - kept
        if not free and not any(-a in wide for a in wide):
            constraints.append(tuple(sorted(set(wide))))
        components.append((wide, sorted(free), trace))
    return tuple(sorted(kept)), constraints, components


def lift(components, high):
    bits = dict(high)
    for wide, free, trace in components:
        for var in free:
            bits[var] = 0
        if not passes(wide, bits):
            assert free
            bits[free[0]] = 1
            assert passes(wide, bits)
        for var, left, right in reversed(trace):
            for value in (0, 1):
                bits[var] = value
                if passes(left, bits) and passes(right, bits):
                    break
            else:
                raise AssertionError("failed to invert a tree contraction")
    return bits


def exhaust(rows, extra_kept=()):
    sites = sorted({abs(a) for row in rows for a in row} | set(extra_kept))
    kept, constraints, components = project(rows, extra_kept)
    true_projection = set()
    for vals in product(range(2), repeat=len(sites)):
        bits = dict(zip(sites, vals))
        if all(passes(row, bits) for row in rows):
            true_projection.add(tuple(bits[v] for v in kept))
    for vals in product(range(2), repeat=len(kept)):
        high = dict(zip(kept, vals))
        feasible = all(passes(row, high) for row in constraints)
        assert feasible == (vals in true_projection)
        if feasible:
            full = lift(components, high)
            assert all(passes(row, full) for row in rows)
            assert all(full[v] == high[v] for v in kept)
    return 2 ** len(kept)


def signed_chain(wide, fresh):
    head = wide[0]
    rows = []
    for lit in wide[1:-2]:
        rows.append((head, lit, fresh))
        head = -fresh
        fresh += 1
    rows.append((head, *wide[-2:]))
    return rows, fresh


def canonical(row):
    return min(tuple(sorted(row)), tuple(sorted(-a for a in row)))


def certified_table(accepted, witness):
    mask = sum(1 << word for word in accepted)
    assert mask >> witness & 1
    _, actual = reconstructed(3, mask, witness)
    assert actual == mask
    return actual


def oddify_fixture(rows, rng):
    sites = sorted({abs(a) for row in rows for a in row})
    kept = {v for v, d in Counter(abs(a) for row in rows for a in row).items() if d >= 3}
    words = []
    for vals in product(range(2), repeat=len(sites)):
        bits = dict(zip(sites, vals))
        if all(passes(row, bits) for row in rows):
            patterns = tuple(sum((bits[abs(a)] ^ (a < 0)) << j for j, a in enumerate(row))
                             for row in rows)
            words.append((tuple(bits[v] for v in sorted(kept)), patterns))
    if not words:
        return 0, 0
    high, target = rng.choice(words)
    fiber = [pat for h, pat in words if h == high]
    assert fiber.count(target) == 1
    masks = [1 << w for w in target]
    even_trials = 0
    final_count = 1
    for i, w in enumerate(target):
        candidates = []
        for omit in range(1, 7):
            if omit == w:
                continue
            table = certified_table(set(range(1, 7)) - {omit}, w)
            masks[i] = table
            count = sum(all(mask >> v & 1 for mask, v in zip(masks, pat)) for pat in fiber)
            even_trials += count % 2 == 0
            candidates.append((table, count))
        assert sum(count for _, count in candidates) % 2 == 1
        masks[i], final_count = next(pair for pair in candidates if pair[1] % 2 == 1)
    assert all(mask >> v & 1 for mask, v in zip(masks, target))
    return final_count, even_trials


def coupled_fixture(rng):
    size = 37
    shifts = [0, 1, 3, 4, 6, 9, 14, 17, 21, 25]
    wide_rows = []
    rows = []
    fresh = size + 1
    for i in range(size):
        sites = [1 + (i + offset) % size for offset in shifts]
        # Force initial failures, then include unrestricted occurrence signs.
        wide = tuple(v if i < 4 or rng.randrange(2) else -v for v in sites)
        chain, fresh = signed_chain(wide, fresh)
        rows.extend(tuple(-a for a in row) if rng.randrange(2) else row for row in chain)
        wide_rows.append(wide)
    rng.shuffle(rows)
    renaming = list(range(1, fresh))
    rng.shuffle(renaming)
    rows = [tuple(renaming[abs(a) - 1] * (1 if a > 0 else -1) for a in row) for row in rows]
    orig_wide = [tuple(renaming[abs(a) - 1] * (1 if a > 0 else -1) for a in row)
                 for row in wide_rows]
    kept, constraints, components = project(rows)
    assert len(kept) == len(constraints) == size
    assert Counter(map(canonical, constraints)) == Counter(map(canonical, orig_wide))
    x = Fraction(1, 91)
    assert Fraction(2, 512) <= x * (1 - x) ** 90
    high = dict.fromkeys(kept, 0)
    resamples = 0
    while bad := next((row for row in constraints if not passes(row, high)), None):
        for a in bad:
            high[abs(a)] = rng.randrange(2)
        resamples += 1
        assert resamples < 10000
    assert resamples
    full = lift(components, high)
    counts = Counter(abs(a) for row in rows for a in row)
    copy_tables = 0
    for v in kept:
        assert counts[v] == 10
        for _ in range(counts[v] - 2):
            w = 7 * full[v]
            certified_table({w}, w)
            copy_tables += 1
    for row in rows:
        w = sum((full[abs(a)] ^ (a < 0)) << j for j, a in enumerate(row))
        omit = next(i for i in range(1, 7) if i != w)
        certified_table(set(range(1, 7)) - {omit}, w)
    return len(rows), copy_tables, resamples


def padding_and_list():
    omitted = {(1, 2, 3), (4, 5, 6)}
    padding = [row for row in combinations(range(1, 7), 3) if row not in omitted]
    assert set(Counter(a for row in padding for a in row).values()) == {9}
    proper = []
    for vals in product(range(2), repeat=6):
        if all(passes(row, dict(enumerate(vals, 1))) for row in padding):
            proper.append(vals)
    assert set(proper) == {(0, 0, 0, 1, 1, 1), (1, 1, 1, 0, 0, 0)}
    assert Fraction(4, 27) < Fraction(1, 4)
    # Fixed orientations, independent occurrence signs on overlapping scopes.
    scopes = [(1, 2, 3), (2, 3, 4), (1, 3, 4)]
    bits = {1: 1, 2: 0, 3: 0, 4: 1}
    survivors = 0
    for signs in product((1, -1), repeat=9):
        rows = [tuple(a * signs[3 * i + j] for j, a in enumerate(row))
                for i, row in enumerate(scopes)]
        survivors += all(passes(row, bits) for row in rows)
    assert survivors == 6 ** 3
    for omitted_word in range(1, 7):
        passing = set(range(1, 7)) - {omitted_word}
        for w in passing:
            certified_table(passing, w)
    for w in (0, 7):
        certified_table({w}, w)


def main():
    rng = Random(1530)
    fixtures = [
        ([(1, 2, 3), (1, 2, -3)], []),
        ([(1, 2, 3), (2, 4, -1), (4, -3, 5)], []),
        ([(1, 2, 3), (-3, 1, 2)], [1, 2]),
        ([(1, 2, 3), (-3, -1, 2)], [1, 2]),
    ]
    for _ in range(200):
        n = rng.randint(3, 8)
        rows = [tuple(v * rng.choice((1, -1)) for v in rng.sample(range(1, n + 1), 3))
                for _ in range(rng.randint(1, 11))]
        fixtures.append((rows, [v for v in range(1, n + 1) if rng.randrange(5) == 0]))
    high_assignments = sum(exhaust(rows, kept) for rows, kept in fixtures)
    padding_and_list()
    native, copies, resamples = coupled_fixture(rng)
    trials = [oddify_fixture(rows, rng) for rows, _ in fixtures]
    assert max(k for k, _ in trials) > 1 and sum(even for _, even in trials)
    print(f"{len(fixtures)} exact projections, {high_assignments} kept assignments")
    print(f"{native} passing ternaries, {copies} retained copy tables, {resamples} resamplings")
    print("18-row padding has two complementary words; 216/512 random signings survive")
    print(f"{sum(k > 0 for k, _ in trials)} odd contractions; "
          f"{sum(even for _, even in trials)} even one-deletion candidates")


if __name__ == "__main__":
    main()
