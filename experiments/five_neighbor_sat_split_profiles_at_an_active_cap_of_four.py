"""Replay the guarded split search for the four-active-occurrence SAT cell checkpoint."""

import argparse
from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import combinations

import z3

from forcing_four_literal_clauses_on_five_neighbor_sat_cells import FOUR, split_formula


# Entries are (earlier node, mask of short clauses to extend, append a conjunction).
# In each node the short clauses are sorted by (length, used conjunction).
CERTIFICATE = (
    None,
    ((0, 1, 0), (0, 1, 0)),
    ((1, 3, 0), (1, 3, 0)),
    ((2, 15, 0), (0, 1, 1)),
    ((3, 31, 0), (0, 1, 1)),
    ((4, 3, 0), (4, 3, 0)),
    ((1, 3, 0), (0, 1, 0)),
    ((6, 7, 0), (0, 1, 0)),
    ((7, 15, 0), (0, 1, 1)),
    ((8, 7, 0), (0, 1, 0)),
    ((9, 7, 0), (0, 1, 0)),
    ((5, 15, 0), (10, 3, 1)),
    ((11, 31, 0), (0, 1, 1)),
    ((12, 3, 0), (12, 3, 0)),
    ((13, 3, 0), (12, 3, 0)),
    ((14, 7, 0), (0, 1, 0)),
    ((15, 3, 0), (15, 3, 0)),
    ((13, 3, 0), (13, 3, 0)),
    ((16, 3, 1), (17, 15, 0)),
    ((18, 3, 0), (18, 3, 0)),
)


def residual(profile, mask, conjunction):
    """Each entry encodes twice the clause length plus the presence of a conjunction."""
    assert mask and mask < 1 << len(profile)
    remaining = []
    for i, entry in enumerate(profile):
        if mask >> i & 1:
            assert not (conjunction and entry % 2)
            entry += 2 + conjunction
        if entry < 8:
            remaining.append(entry)
    return tuple(sorted(remaining))


def replay_certificate():
    profiles, sizes = [(0,)], [1]
    largest_use = largest_merged = 0
    for steps in CERTIFICATE[1:]:
        parts = []
        counts = [0, 0]
        for previous, mask, marked in steps:
            parts.extend(residual(profiles[previous], mask, marked))
            counts[marked] += mask.bit_count()
        ordinary, protected = counts
        assert ordinary and sum(marked for _, _, marked in steps) <= 1
        # The ordinary side is split as evenly as possible across the two aliases.
        actual = ordinary if not protected else protected + (ordinary + 1)//2
        largest_use = max(largest_use, actual)
        largest_merged = max(largest_merged, ordinary + protected)
        profiles.append(tuple(sorted(parts)))
        sizes.append(sum(sizes[previous] for previous, _, _ in steps))
    assert not profiles[-1]
    result = sizes[-1], largest_use, largest_merged, max(map(len, profiles))
    assert result == (404, 4, 6, 5)
    return result


def search(maximum_short, maximum_merged, target=()):
    """Find the fewest leaves among the stated binary splits below the profile-size cap."""
    base = (0,)
    queue = [(1, base)]
    best = {base: 1}
    settled = set()
    options = defaultdict(dict)
    joins = 0
    while queue:
        weight, profile = heappop(queue)
        if profile in settled or weight != best[profile]:
            continue
        settled.add(profile)
        if profile == target:
            return weight, len(settled), joins
        for marked in (0, 1):
            eligible = [i for i, t in enumerate(profile) if not marked or t % 2 == 0]
            limit = 3 if marked else maximum_merged - 1
            for count in range(1, min(len(eligible), limit) + 1):
                catalog = options[marked, count]
                for subset in combinations(eligible, count):
                    mask = sum(1 << i for i in subset)
                    remaining = residual(profile, mask, marked)
                    if remaining in catalog:
                        continue
                    catalog[remaining] = weight
                    for other_marked in (0, 1):
                        if marked and other_marked:
                            continue
                        bound = maximum_merged if marked or other_marked else 4
                        for n in range(1, bound - count + 1):
                            ordinary, protected = (n, count) if marked else (count, n)
                            if (marked or other_marked) and ordinary > 2*(4-protected):
                                continue
                            for other, other_weight in options[other_marked, n].items():
                                if len(remaining) + len(other) > maximum_short:
                                    continue
                                joins += 1
                                combined = tuple(sorted(remaining + other))
                                price = weight + other_weight
                                if combined not in best or best[combined] > price:
                                    best[combined] = price
                                    heappush(queue, (price, combined))
    return None, len(settled), joins


def static_protection(rows):
    """Allow one protected polarity per five-use variable and at most one per clause."""
    counts = Counter(x for row in rows for x in row)
    high = sorted({abs(x) for x in counts if counts[x] + counts[-x] == 5})
    signs = {v: z3.Bool(f"protect_positive_{v}") for v in high}
    solver = z3.Solver()
    for v in high:
        for x in (v, -v):
            if counts[x] > 3:
                solver.add(signs[v] != (x > 0))
    for row in rows:
        protected = [signs[abs(x)] == (x > 0) for x in row if abs(x) in signs]
        for p, q in combinations(protected, 2):
            solver.add(z3.Or(z3.Not(p), z3.Not(q)))
    return solver.check() == z3.sat


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="replay the larger negative profile searches and every deletion")
    args = parser.parse_args()
    print("cell clauses, highest physical and merged use, maximum short profile", replay_certificate())
    rows, _ = split_formula(FOUR, 4)
    assert not static_protection(rows)
    if args.full:
        assert all(not static_protection(rows[:i] + rows[i+1:]) for i in range(len(rows)))
        print("failed static sign protections, full formula and single deletions", 1+len(rows))
    for cap in range(4, 10 if args.full else 7):
        leaves, states, joins = search(cap, 5)
        assert leaves is None
        print("merged degree five, short cap, reached profiles and candidate joins", cap, states, joins)
    leaves, _, _ = search(5, 6)
    assert leaves == 404
    print("least cell count in the tested width-five binary split class at merged degree six", leaves)
    partial, _, _ = search(6, 5, target=(5, 5, 5))
    assert partial == 20
    print("leaf count with three unfinished two-term clauses at merged degree five", partial)


if __name__ == "__main__":
    main()
