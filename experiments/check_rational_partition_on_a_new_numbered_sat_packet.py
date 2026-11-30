"""Verify a rational piece cover and its rounded native words from signed numbered clauses."""

from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from counting_seed_exchanges import determinant
from fractional_pieces_on_contaminated_numbered_sat_quotients import (
    first_hit_partition, fit_fractional_quartets, fractional_numbered_pair, fractional_packing, piece_menu,
)
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths, verified_ordered_cut_pair
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from verify_received_fractional_quartet_partition import verified_rates, verify_first_hits, verify_fit


def signed_packet(seed):
    """Thirteen overlapping quartet supports on cyclic labels, with one moved incidence."""
    rng = Random(seed)
    names = list(range(1, 70))
    rng.shuffle(names)
    marks = []
    for j in range(13):
        scope = [(j + offset) % 13 for offset in (0, 1, 2, 4)]
        if j == 0:
            scope[0] = 5
        for rep in range(1 + (5 in scope)):
            marks.append((scope, 1 ^ (j % 2) ^ rep))
    assert len(marks) == 18
    stars = []
    forced = 0
    for j, (scope, target) in enumerate(marks):
        signs = [rng.getrandbits(1) for _ in range(3)]
        signs.append(1 ^ target ^ (sum(signs) % 2))
        if target and forced < 2:
            signs = [forced] * 4
            forced += 1
        signed = [names[v] * (-1 if neg else 1) for v, neg in zip(scope, signs)]
        frames = []
        for side, address in enumerate(divmod(j % 225, 15)):
            start = 13 + 28 * side
            equal = 3 if j < 12 else 2
            fillers = []
            for k in range(14):
                a, b = names[start + 2*k:start + 2*k + 2]
                if k < equal:
                    fillers.append((a, b))
                elif k < 2 * equal:
                    fillers.append((-a, -b))
                else:
                    fillers.append((a, -b))
            fillers.insert(address, tuple(signed[2 * side:2 * side + 2]))
            frames.extend(v for pair in fillers for v in pair)
        assert len(set(map(abs, frames))) == 60
        stars.append((j, tuple(frames)))
    return ordinary_rows(stars)


def shuffled_print(rows, decorated):
    printed = [row for block in print_native(rows, decorated)[2] for row in block]
    rng = Random(20321 + int(decorated))
    rng.shuffle(printed)
    return tuple(tuple(row[(j + i) % 3] for j in range(3)) for i, row in enumerate(printed))


def read_tables(record):
    """Read the cyclic addresses and all opposite-bank pairs from the numbered source."""
    valid = list(full_block_quotients(record, block_lengths(len(record.stars))))
    assert [length for length, _ in valid] == [1]
    _, quotient = valid[0]
    names = {abs(v) for row in record.rows for v in row[1:]}
    assert len({quotient.coordinates[v][0] for v in names}) == len(names) == 69
    # Every site is unique in a star and every recovered type is a singleton.
    # Its first signed occurrence in pivot order fixes the public full-bank frame.
    first = {}
    stars = {}
    for j, star in enumerate(record.stars):
        rows = record.rows[30*j:30*j+30]
        stars[star.pivot] = rows
        for _, a, b in rows:
            for lit in (a, b):
                site, phase = quotient.coordinates[abs(lit)]
                first.setdefault(site, phase ^ (lit < 0))

    def tally(all_pairs):
        counts = defaultdict(Counter)
        for star in record.stars:
            rows = stars[star.pivot]
            if all_pairs:
                pairs = product((r for r in rows if r[0] > 0), (r for r in rows if r[0] < 0))
            else:
                pairs = [(record.rows[star.positive_row], record.rows[star.negative_row])]
            for left, right in pairs:
                bits = []
                target = 1
                for lit in (*left[1:], *right[1:]):
                    site, phase = quotient.coordinates[abs(lit)]
                    bits.append(site)
                    target ^= phase ^ (lit < 0) ^ (first[site] if all_pairs else 0)
                counts[tuple(sorted(bits))][target] += 1
        return counts

    return stars, names, tally(False), tally(True)


def invisible_bad_prices(counts, menu, packing):
    """Perturb exact constraints while preserving both objective values and every floating value."""
    eps = Fraction(1, 1 << 90)
    weights = packing.weights.copy()
    a, b = [s for s in weights if menu[s] == 1][:2]
    weights[a] += eps
    weights[b] -= eps
    dual = packing.dual.copy()
    u, v = list(sorted(dual))[:2]
    dual[u] -= eps
    dual[v] += eps
    assert all(float(w) == float(packing.weights[k]) for k, w in weights.items())
    assert all(float(w) == float(packing.dual[k]) for k, w in dual.items())
    for damaged, reason in ((replace(packing, weights=weights), "site capacity exceeded"),
                            (replace(packing, dual=dual), "dual constraint below piece profit")):
        try:
            verified_rates(counts, menu, damaged, 4, Fraction(1, 1024))
        except ValueError as exc:
            assert str(exc) == reason
        else:
            raise AssertionError("an infeasible, objective-preserving certificate was accepted")


def alternate_controls(counts, menu, packing, fit, expected):
    masses, rates = verified_rates(counts, menu, packing, 4, Fraction(1, 1024))
    swapped = (fit.pieces[1], fit.pieces[0], *fit.pieces[2:])
    try:
        verify_first_hits(masses, rates, swapped, expected)
    except ValueError as exc:
        assert str(exc) == "rounding did not minimize the next cost"
    else:
        raise AssertionError("the reordered transcript preserved only the final cut")
    # Four-site pieces are just the input supports. At most three are disjoint on 13 sites.
    integral = max(sum(menu[s] for s in batch) for n in (1, 2, 3)
                   for batch in combinations(menu, n) if len(set().union(*batch)) == 4*n)
    assert integral == 3
    _, starts = piece_menu(counts, 4)
    tolerance = Fraction(1, 16)
    alternate = fractional_packing(masses, menu, starts, tolerance=tolerance, use_solver=False)
    _, completed = verified_rates(counts, menu, alternate, 4, tolerance)
    parts, mean = first_hit_partition(masses, alternate)
    trace = verify_first_hits(masses, completed, parts, mean)
    assert integral < alternate.preserved <= packing.preserved <= alternate.upper
    assert alternate.preserved == Fraction(231, 73) and trace[-1] == 15
    return alternate.preserved, alternate.upper


def audit_received(printed, power):
    record, decorated = record_from_native(printed)
    stars, names, cyclic, full = read_tables(record)
    central = set().union(*cyclic)
    doubled = [set(s) for s, w in cyclic.items() if w.total() == 2]
    (hub,) = set.intersection(*doubled)
    assert all(w.total() == 1 + (hub in s) for s, w in cyclic.items())
    incidence = [[int(v in scope) for scope in sorted(cyclic)] for v in sorted(central)]
    assert abs(determinant(incidence)) == 228
    receipts = []

    def checked_fit(counts, limit):
        expected_table = (cyclic, full)[len(receipts)]
        assert counts == expected_table
        cap = max(4, limit)
        menu, _ = piece_menu(counts, cap)
        fit, packing, expected = fit_fractional_quartets(counts, cap)
        trace, discarded = verify_fit(counts, menu, packing, cap, fit, expected)
        denominator = lcm(*(w.denominator for w in packing.weights.values()))
        if len(menu) in (13, 573):
            # A second, explicit dual follows from the observed multiplicities alone.
            sites = set().union(*counts)
            prices = {v: Fraction(1, 4) + (v == hub) if v in central else Fraction(9, 2)
                      for v in sites}
            assert all(sum(prices[v] for v in part) >= value for part, value in menu.items())
            assert sum(prices.values()) == packing.preserved == packing.upper
            assert denominator == 228
        if len(menu) == 13:
            invisible_bad_prices(counts, menu, packing)
            alternate_controls(counts, menu, packing, fit, expected)
        if len(menu) == 14:
            # A dual is certified on the offered menu. A different legal size-12 piece can do better.
            best_hole = max(sum(w.total() for s, w in counts.items() if v not in s) for v in central)
            assert best_hole == 15 > packing.upper == 11
        receipts.append((len(menu), len(packing.weights), packing.preserved, denominator,
                         len(fit.pieces), trace[0], fit.cut_weight, discarded[0], discarded[1],
                         fit.internal_loss, fit.measured_loss))
        return fit

    observed = verified_ordered_cut_pair(printed, state_power=power, fit_counts=checked_fit)
    public = fractional_numbered_pair(printed, state_power=power)
    assert observed == public and len(receipts) == 2
    assert (public.block_length, public.method, public.costs) == (1, "cyclic marks", (50, 48))
    identity = {abs(v): abs(v) for row in printed for v in row}
    for word, cost in zip(public.words, public.costs):
        assert word.keys() == identity.keys() and all(b in (0, 1) for b in word.values())
        assert literal_score(printed, word) == literal_score(record.rows, word) == cost
    for bit in (0, 1):
        word, cost = complete_literal_word(printed, record.rows, decorated, identity, stars,
                                          dict.fromkeys(names, bit))
        assert literal_score(printed, word) == cost == 51
    assert 32 * max(public.costs) < 3 * len(record.rows) < 32 * 51
    return receipts


if __name__ == "__main__":
    rows = signed_packet(1)
    for decorated in (False, True):
        printed = shuffled_print(rows, decorated)
        for power in (1, 3):
            print(len(printed), power, audit_received(printed, power), flush=True)
