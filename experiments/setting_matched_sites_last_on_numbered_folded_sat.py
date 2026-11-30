"""Choose safe values on two ports of a high scope before filling its matched port."""

from collections import Counter
from dataclasses import dataclass

from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word
from independent_separating_parities_for_two_scope_sat import read_scopes
from matched_components_at_the_clause_cutoff import maximum_matching


@dataclass
class LastMatching:
    word: dict
    matched_sites: dict
    unmatched_lows: tuple
    failed_clauses: int


def last_matching_assignment(counts):
    """Solve covered low scopes and every high scope of a two-plus-three input."""
    totals, holes, incident = read_scopes(counts)
    lows = tuple(sorted(scope for scope in totals if totals[scope] == 2))
    highs = tuple(sorted(scope for scope in totals if totals[scope] == 3))
    eligible = {low: {} for low in lows}
    for site in sorted(incident):
        low, high = sorted(incident[site], key=totals.get)
        port = 1 << low.index(site)
        if any(corner ^ port in holes[low] for corner in holes[low]):
            continue
        eligible[low].setdefault(high, site)
    matching, reverse = maximum_matching(lows, eligible)
    sites = {low: eligible[low][high] for low, high in matching.items()}
    high_ports = {high: sites[low] for high, low in reverse.items()}

    word = {}
    for high in highs:
        matched_site = high_ports.get(high)
        port = 1 << high.index(matched_site) if matched_site is not None else 0
        safe = next(corner for corner in range(8)
                    if corner not in holes[high] and corner ^ port not in holes[high])
        for j, site in enumerate(high):
            if site != matched_site:
                word[site] = (safe >> j) & 1
    for low, site in sites.items():
        partial = sum(word[v] << j for j, v in enumerate(low) if v != site)
        word[site] = int(partial in holes[low])

    unmatched = tuple(low for low in lows if low not in sites)
    failed = sum(count for row, count in counts.items()
                 if all(word[abs(lit)] == (lit < 0) for lit in row))
    # A repeated identical low clause can cost two on an unmatched scope.
    budget = sum(2 if len(holes[low]) == 1 else 1 for low in unmatched)
    if failed > budget:
        raise ArithmeticError("literal loss exceeded the unmatched low-scope allowance")
    return LastMatching(word, sites, unmatched, failed)


def matching_last_old_word(rows):
    return last_matching_assignment(Counter(tuple(row) for row in rows)).word


def matching_last_numbered_word(printed):
    """Read the old clauses at the true quotient and verify a complete named word."""
    return closest_numbered_word(printed, matching_last_old_word)
