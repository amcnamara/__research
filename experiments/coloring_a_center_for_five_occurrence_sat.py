"""Choose an old word by testing color signs against the actual signed clauses."""

from collections import Counter, defaultdict
from collections.abc import Mapping
from itertools import combinations
from math import comb


def majority_color_word(rows):
    """Return bits keyed by old positive site IDs. Repeated clauses retain their weight."""
    neighbors = defaultdict(set)
    degrees = Counter()
    balance = Counter()
    clauses = Counter(rows) if isinstance(rows, Mapping) else Counter(map(tuple, rows))
    if not clauses:
        raise ValueError("expected a nonempty exact-five source")
    for row, count in clauses.items():
        sites = tuple(map(abs, row))
        if len(sites) != 3 or len(set(sites)) != 3 or 0 in sites:
            raise ValueError("expected three distinct nonzero sites per clause")
        if not isinstance(count, int) or count < 1:
            raise ValueError("expected positive integer occurrence counts")
        for v in row:
            site = abs(v)
            degrees[site] += count
            balance[site] += count if v > 0 else -count
            neighbors[site].update(w for w in sites if w != site)
    if set(degrees.values()) != {5}:
        raise ValueError("this center requires five occurrences at each site")

    colors = {}
    for site in sorted(neighbors):
        used = {colors[w] for w in neighbors[site] if w in colors}
        colors[site] = next(c for c in range(11) if c not in used)

    best_loss = sum(clauses.values()) + 1
    for plus_count in (6, 7, 11):
        for subset in combinations(range(11), plus_count):
            plus = set(subset)
            word = {v: int((balance[v] > 0) == (c in plus)) for v, c in colors.items()}
            loss = sum(n for row, n in clauses.items()
                       if all(word[abs(v)] == (v < 0) for v in row))
            if loss < best_loss:
                best_loss, best_word = loss, word
                if not loss:
                    return word
    return best_word


if __name__ == "__main__":
    from fractions import Fraction
    from random import Random

    from odd_sat_prices_on_multiply_signed_scopes import equally_incompatible_cycles

    # Distinct-color moments via exact hypergeometric probabilities.
    for degree, expected in enumerate((1, Fraction(3, 13), 0, 0)):
        moment = Fraction()
        for nplus, weight in ((6, 44), (7, 55), (11, 5)):
            for positive in range(degree + 1):
                ways = comb(nplus, positive) * comb(11 - nplus, degree - positive)
                moment += Fraction(weight * ways * (-1)**(degree - positive),
                                   104 * comb(11, degree))
        assert moment == expected

    rng = Random(19045)
    results = []
    for parts in (5, 11, 19):
        for mixed in (False, True):
            base = equally_incompatible_cycles(parts, parts, multiple=mixed)
            for rows in (base, [tuple(v * rng.choice((-1, 1)) for v in row) for row in base]):
                counts = Counter(rows)
                word = majority_color_word(rows)
                assert majority_color_word(counts) == word
                failed = sum(all(word[abs(v)] == (v < 0) for v in row) for row in rows)
                assert 65 * failed <= 7 * len(rows)
                results.append((len(rows), failed))
    assert any(failed for _, failed in results)
    assert sum(comb(11, k) for k in (6, 7, 11)) == 793
    assert 41_882_900_000 * 65 // 7 == 388_912_642_857
    print("Exact color moments and signed occurrence scores (clauses, losses):", results)

    from unittest.mock import patch

    from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
    from check_weighted_majority_on_one_joined_signed_sat_print import literal_loss, switched_source
    import reading_exclusive_domains_on_the_complete_folded_sat_display as reader
    from separating_genuine_folded_sat_mask_names import hidden_overlap_inventory

    for exchanged in (False, True):
        held = hidden_overlap_inventory(51291, exchange=exchanged)
        source = switched_source(held.frames, 1)
        for decorated in (False, True):
            printed = printed_rows(source, decorated)
            measured = []

            def traced_center(rows):
                rows = tuple(rows)
                word = majority_color_word(rows)
                measured.append((len(rows), literal_loss(rows, word)))
                return word

            with patch.object(reader, "numbered_two_domain_word",
                              wraps=reader.numbered_two_domain_word) as section:
                word, cost = reader.numbered_exclusive_word(printed, 4, old_word=traced_center)
            assert section.call_count == 1 and measured == [(25, 0)]
            assert cost == literal_loss(printed, word) == 0
            print("Exchanged, decorated, native clauses, measured old loss, native loss:",
                  exchanged, decorated, len(printed), measured[0][1], cost)
