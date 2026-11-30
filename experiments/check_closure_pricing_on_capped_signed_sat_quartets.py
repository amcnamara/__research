"""Exhaustive flow checks and complete replays of the two failed four-copy exchange packets."""

from fractions import Fraction
from itertools import combinations
from random import Random

from check_rational_partition_on_a_new_numbered_sat_packet import shuffled_print, signed_packet
from check_unconditioned_three_occurrence_native_sources import literal_score
from closure_pricing_on_capped_signed_sat_quartets import (
    component_price, cyclic_sites, extremal_closures, piece_value, price_components, price_piece,
    priced_cyclic_pair, reduced_value,
)
from connected_five_clause_folded_sat_fixture import numbered_rows
from fractional_pieces_on_contaminated_numbered_sat_quotients import fit_fractional_quartets, piece_menu
from nonlocal_five_clause_exchanges_on_a_stub_expander import exchange_inventory, exchanged_source
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from verify_received_fractional_quartet_partition import verify_fit


def all_parts(sites):
    return (frozenset(s) for k in range(len(sites)+1) for s in combinations(sites, k))


def exhaustive_prices():
    rng = Random(14097)
    checked = 0
    for n in range(4, 10):
        for _ in range(8):
            sites = tuple(range(n))
            masses = {s: rng.randrange(1, 5) for s in combinations(sites, 4) if rng.randrange(3) == 0}
            dual = {v: Fraction(rng.randrange(7), rng.randrange(1, 6)) for v in sites}
            forced = frozenset(rng.sample(sites, rng.randrange(3)))
            limit = rng.randrange(len(forced), n+1)
            scores = {s: reduced_value(masses, dual, s) for s in all_parts(sites) if forced <= s}
            truth = max(w for s, w in scores.items() if len(s) <= limit)
            size_best = {}
            for s, w in scores.items():
                size_best[len(s)] = max(w, size_best.get(len(s), w))
            slopes = {Fraction(), Fraction(2, 3)}
            for a, b in combinations(sorted(size_best), 2):
                slope = Fraction(size_best[b]-size_best[a], b-a)
                if slope >= 0:
                    slopes.add(slope)
            best = None
            for slope in sorted(slopes):
                low, high, net = extremal_closures(masses, dual, slope, forced)
                value = max(w - slope*len(s) for s, w in scores.items())
                winners = [s for s, w in scores.items() if w - slope*len(s) == value]
                assert net == value and low == frozenset.intersection(*winners)
                assert high == frozenset.union(*winners)
                bound = value + slope*limit
                best = bound if best is None else min(best, bound)
                checked += 1
            result = price_piece(masses, dual, limit, forced=forced)
            assert result.lower <= truth <= result.upper == best
            slope = result.unbranched_multiplier
            assert max(w + slope*(limit-len(s)) for s, w in scores.items()) == best
            assert result.flows <= n+1
            assert all(forced <= s and len(s) <= limit and scores[s] > 0 for s in result.columns)
            if not forced:
                branched = component_price(masses, dual, limit)
                assert branched.lower <= truth <= branched.upper <= best
                if n <= limit+1:
                    assert branched.lower == truth == branched.upper
    return checked


def unresolved_gap():
    sites = tuple(range(9))
    masses = {s: 1 for s in combinations(sites, 4)}
    dual = dict.fromkeys(sites, 1)
    exact = max(reduced_value(masses, dual, s) for s in all_parts(sites) if len(s) <= 5)
    basic = price_piece(masses, dual, 5)
    omissions = component_price(masses, dual, 5)
    anchored = price_piece(masses, dual, 5, forced=frozenset(sites[:4]))
    assert exact == basic.lower == omissions.lower == 0
    assert not basic.columns and not omissions.columns and not anchored.columns
    assert (basic.unbranched_multiplier, basic.upper, omissions.upper) == (13, 65, Fraction(155, 4))
    assert (anchored.unbranched_multiplier, anchored.upper) == (24, 21)
    return exact, basic.upper, omissions.upper, anchored.upper


def small_packet():
    receipts = []
    for decorated in (False, True):
        printed = shuffled_print(signed_packet(1), decorated)
        record, dec = record_from_native(printed)
        stars, sites, counts = cyclic_sites(record)
        masses = {s: w.total() for s, w in counts.items()}
        limit = 12
        fit, packing, expected = fit_fractional_quartets(counts, limit)
        menu, _ = piece_menu(counts, limit)
        verify_fit(counts, menu, packing, limit, fit, expected)
        assert packing.preserved == packing.upper == 11
        scalar = price_piece(masses, packing.dual, limit)
        first = component_price(masses, packing.dual, limit)
        assert (scalar.lower, scalar.upper, scalar.unbranched_multiplier) == (4, Fraction(84,13), Fraction(7,13))
        assert first.lower == first.upper == 4 and len(first.columns) == 11
        assert max(reduced_value(masses, packing.dual, s) for s in all_parts(packing.dual)
                   if len(s) <= limit) == 4
        fit, packing, expected = fit_fractional_quartets(counts, limit, extra_pieces=first.columns)
        menu.update((s, piece_value(masses, s)) for s in first.columns)
        verify_fit(counts, menu, packing, limit, fit, expected)
        last = component_price(masses, packing.dual, limit)
        assert last.lower == last.upper == 0 and not last.columns
        assert all(reduced_value(masses, packing.dual, s) <= 0
                   for s in all_parts(packing.dual) if len(s) <= limit)
        assert packing.preserved == packing.upper == 15 and fit.cut_weight == 3
        mapping = {abs(v): abs(v) for row in printed for v in row}
        costs = []
        for flip in (0, 1):
            bits = {v: fit.word.get(v, 0) ^ flip for v in sites}
            word, cost = complete_literal_word(printed, record.rows, dec, mapping, stars, bits)
            assert word.keys() == mapping.keys() and literal_score(printed, word) == cost
            costs.append(cost)
        for bad in (set(packing.dual), {max(sites)+1}, set()):
            try:
                fit_fractional_quartets(counts, limit, extra_pieces=(bad,))
            except ValueError as exc:
                assert "extra piece" in str(exc)
            else:
                raise AssertionError("accepted an invalid external piece")
        receipts.append((len(printed), first.flows, last.flows, packing.preserved, tuple(costs)))
    return receipts


def expanded_replay(subset, expected, expected_proposals):
    source = exchanged_source(1, 64, old_gauge=301)
    rows = numbered_rows(exchange_inventory(source, subset=subset, heavy=1), 4)
    receipts = []
    for decorated in (False, True):
        printed = shuffled_print(rows, decorated)
        pair = priced_cyclic_pair(printed)
        names = {abs(v) for row in printed for v in row}
        for word, loss in zip(pair.words, pair.costs):
            assert word.keys() == names and all(v in (0, 1) for v in word.values())
            assert literal_score(printed, word) == loss
        record, _ = record_from_native(printed)
        stars, sites, counts = cyclic_sites(record)
        pivots = len(record.stars)
        cap = 3*(pivots.bit_length()-1)
        original, _ = piece_menu(counts, cap)
        masses = {s: w.total() for s, w in counts.items()}
        base_dual = None
        actual = []
        for trial in pair.trials:
            supplied = (trial.column,) if trial.column else ()
            fit, packing, mean = fit_fractional_quartets(counts, cap, extra_pieces=supplied)
            menu = dict(original)
            gain = 0
            if supplied:
                menu[trial.column] = piece_value(masses, trial.column)
                gain = reduced_value(masses, base_dual, trial.column)
                assert trial.column not in original and gain > 0
            else:
                base_dual = packing.dual
            verify_fit(counts, menu, packing, cap, fit, mean)
            assert packing.preserved == packing.upper == trial.preserved
            assert (fit.cut_weight, fit.measured_loss) == (trial.deletion, trial.marked_errors)
            assert trial.costs[0] == trial.costs[1]
            actual.append((len(trial.column), gain, trial.preserved, trial.deletion,
                           trial.marked_errors, trial.costs[0]))
        assert actual == expected and (pair.flows, pair.proposed) == expected_proposals
        assert 16*max(pair.costs) < 45*pivots <= 16*min(pair.trials[0].costs)
        joint = None
        if pivots == 144:
            prices = price_components(counts, base_dual, cap, omit_one=False)
            columns = set().union(*(p.columns for p in prices))
            fit, packing, mean = fit_fractional_quartets(counts, cap, extra_pieces=columns)
            menu = dict(original)
            menu.update((part, piece_value(masses, part)) for part in columns)
            verify_fit(counts, menu, packing, cap, fit, mean)
            mapping = {v: v for v in names}
            losses = []
            for flip in (0, 1):
                bits = {v: fit.word.get(v, 0) ^ flip for v in sites}
                word, cost = complete_literal_word(printed, record.rows, decorated, mapping, stars, bits)
                assert word.keys() == mapping.keys() and literal_score(printed, word) == cost
                losses.append(cost)
            joint = packing.preserved, fit.cut_weight, fit.measured_loss, tuple(losses)
            assert joint == (109,35,4,(408,408))
        receipts.append((len(printed), pivots, cap, pair.flows, pair.proposed, actual, joint))
    return receipts


if __name__ == "__main__":
    print("Exact rational slopes with both extremal mincut checks", exhaustive_prices(), flush=True)
    print("Nine-site exact, scalar, excluded-site and anchored bounds", unresolved_gap(), flush=True)
    print("Both cap-12 full-dual certificates and native scores", small_packet(), flush=True)
    print("144-pivot received replays", expanded_replay((0, 1, 4, 5), [
        (0,0,79,65,5,428), (20,8,87,57,4,396)], (21,4)), flush=True)
    print("336-pivot received replays", expanded_replay(range(8), [
        (0,0,228,108,9,952), (24,10,234,102,8,964), (24,10,234,102,10,932)], (50,33)), flush=True)
