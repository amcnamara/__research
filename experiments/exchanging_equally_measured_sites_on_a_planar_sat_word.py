"""Exchange pure planar SAT sites with the same received measurement column."""

from collections import defaultdict
from itertools import combinations


def exchanged_exterior(repair, result):
    """Make one cost-decreasing pass. Every accepted exchange preserves all observations and spins."""
    prices = repair.prices
    groups = defaultdict(list)
    incident = defaultdict(list)
    for site, group in repair.where.items():
        groups[group, repair.columns[site]].append(site)
    for kind, ends_at, ends, weight in prices.tables:
        if kind < 2:
            for group in ends_at:
                if group in repair.special:
                    incident[group].append((ends, weight))

    def affected_cost(group, word):
        total = 0
        for ends, weight in incident[group]:
            counts = [0, 0]
            for i, ((v, a), (w, b)) in enumerate(zip(*ends, strict=True)):
                if ((word >> v) & 1) != a and ((word >> w) & 1) != b:
                    counts[i // 15] += 1
            total += weight * min(counts)
        return total

    word, changes = result.word, []
    # Visit classes by their physical sites, independently of their syndrome coordinates.
    for sites in sorted(tuple(sorted(sites)) for sites in groups.values() if len(sites) > 1):
        group = repair.where[sites[0]]
        cost = None
        for i, j in combinations(sites, 2):
            deviations = word ^ repair.pure
            if ((deviations >> i) & 1) == ((deviations >> j) & 1):
                continue
            if cost is None:
                cost = affected_cost(group, word)
            trial = word ^ (1 << i) ^ (1 << j)
            trial_cost = affected_cost(group, trial)
            if trial_cost < cost:
                changes.append((i, j, cost - trial_cost))
                word, cost = trial, trial_cost
    return word, tuple(changes)
