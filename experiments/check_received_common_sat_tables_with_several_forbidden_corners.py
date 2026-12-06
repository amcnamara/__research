"""Read and score common label tables from numbered physical clauses with repeated old scopes."""

from collections import Counter
from contextlib import ExitStack
from itertools import product
from unittest.mock import patch

import odd_right_characters_from_recovered_signed_sat_domains as odd
import reading_signed_counts_from_punctured_sat_banks as weighted
import reading_signed_sat_multiplicities_with_two_calibrated_banks as calibrated
import reading_union_labels_on_punctured_folded_sat_scopes as punctured
from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from check_odd_right_characters_on_two_numbered_sat_prints import input_digest, word_digest
from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_weighted_majority_on_one_joined_signed_sat_print import diagnostic_frames, literal_loss, switched_source
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters
from odd_sat_prices_on_multiply_signed_scopes import equally_incompatible_cycles, incompatible_counts, quarter_scope_word
from optimized_pivot_prices_for_odd_sat_characters import minority_word


def finite_input(case, decorated):
    """The decoder will receive the signed native clauses alone, with their ordinary numbering."""
    if case in ("simple-double", "mixed-double"):
        rows = equally_incompatible_cycles(5, 1, multiple=case == "mixed-double")
        choose = minority_word
        witness = {abs(v): 1 for row in rows for v in row}
    elif case in ("three-hole", "four-hole"):
        rows = contradictory_source()
        rows[0] = rows[1] if case == "three-hole" else (-rows[0][0], *rows[0][1:])
        choose = majority_word
        witness = {1: 0, 2: 1, 3: 1, 4: 1, 5: 1, 6: 0, 7: 0, 8: 0, 9: 0}
    else:
        raise ValueError("unknown old signing")
    assert all(any(witness[abs(v)] != (v < 0) for v in row) for row in rows)
    assert set(Counter(abs(v) for row in rows for v in row).values()) == {5}
    def producer_center(_, occurrences):
        return choose(row for row, records in occurrences.items() for _ in records)
    frames, diagnostics = diagnostic_frames(False, marker_rows=rows, choose_center=producer_center, scoring_repeats=2)
    raw = switched_source(frames, 1)
    printed = printed_rows(raw, decorated)
    received = tuple(row[i%3:]+row[:i%3] for i, row in enumerate(printed))
    return received, diagnostics


def audit_common_table(packet):
    old, relations, padding = odd.calibrated_right_tables(packet)
    tables = {tuple(indices): words for indices, words in relations}
    scopes = {row: tuple(sorted(map(abs, row))) for row in packet.counts}
    assert set(tables) == set(scopes.values())
    checked = excluded = 0
    for scope, words in tables.items():
        holes = {tuple(int(-v in row) for v in scope) for row, sites in scopes.items() if sites == scope}
        assert set(words) == set(product((0, 1), repeat=3))-holes
        assert len({frozenset(w) for w in words.values()}) == 1
        for label, bits in words.items():
            point = dict(zip(scope, label))
            for row, edges in packet.triangles:
                if scopes[row] != scope:
                    continue
                for (a, b), incidence in edges:
                    if point[incidence.owner] == incidence.bank:
                        assert bits[a] ^ bits[b] == incidence.parity
                        checked += 1
            for (a, b), row, site, side, parity in packet.probes:
                if scopes[row] == scope:
                    assert bits[a] ^ bits[b] == parity ^ (point[site] != side)
                    checked += 1
        for label in holes:
            point = dict(zip(scope, label))
            active = [edges for row, edges in packet.triangles if scopes[row] == scope and
                      all(point[t.owner] == t.bank for _, t in edges)]
            assert active and all(sum(t.parity for _, t in edges) % 2 == 1 for edges in active)
            excluded += 1
    assert sorted(old.clauses) == sorted(packet.counts.elements())
    assert all(padding[a] ^ padding[b] == parity for (a, b), parity in packet.padding)
    return dict(sorted(Counter(map(len, tables.values())).items())), checked, excluded


def received_comparison(printed, rule):
    proposed, valid = [], []
    raw_quotients = calibrated.full_block_quotients
    def trace(record, lengths):
        trial_lengths = tuple(lengths)
        proposed.extend(trial_lengths)
        for length, quotient in raw_quotients(record, trial_lengths):
            valid.append(length)
            yield length, quotient
    charts = []
    with patch.object(calibrated, "full_block_quotients", trace):
        for chart in odd.numbered_calibrated_character_pairs(printed, old_word=rule):
            sizes, checks, excluded = audit_common_table(chart.packet)
            counts = tuple(chart.packet.counts.elements())
            chosen = chart.centers["chosen"]
            model = SharedRightCharacters(counts, chosen)
            mass = incompatible_counts(counts, model.word)
            scores = {name: tuple(literal_loss(printed, w) for w, _ in pair)
                      for name, pair in chart.readouts.items()}
            assert all(scores[n] == tuple(c for _, c in pair) for n, pair in chart.readouts.items())
            word_ids = tuple(word_digest(w) for w, _ in chart.readouts["chosen-odd"])
            charts.append((chart.length, sizes, checks, excluded, mass, scores, word_ids))
    return tuple(proposed), tuple(valid), charts


def public_trace(printed, rule):
    counts = Counter()
    before = []
    def count(module, name):
        function = getattr(module, name)
        def measured(*args, **kwargs):
            key = (name, kwargs["repetitions"]) if name == "recovered_odd_exterior" else name
            counts[key] += 1
            result = function(*args, **kwargs)
            if name == "occurrence_weighted_numbered_word":
                assert kwargs["right_exterior"].func is odd.recovered_odd_exterior
                before.append((result[1], word_digest(result[0])))
            return result
        return measured
    with ExitStack() as stack:
        for module, name in ((odd, "occurrence_weighted_numbered_word"), (odd, "recovered_odd_exterior"),
                             (punctured, "named_two_sat"), (weighted, "occurrence_counts"),
                             (weighted, "punctured_domain_relations")):
            stack.enter_context(patch.object(module, name, count(module, name)))
        full, cost = odd.numbered_odd_character_word(printed, 4, old_word=rule, occurrence_weighted=True)
    assert len(before) == 1 and literal_loss(printed, full) == cost
    stages = (counts["named_two_sat"], counts["occurrence_counts"], counts["punctured_domain_relations"],
              counts["recovered_odd_exterior", 4], counts["recovered_odd_exterior", 1])
    return before[0][0], cost, stages, word_digest(full)


def compare(case, decorated):
    printed, diagnostics = finite_input(case, decorated)
    rule = minority_word if case.endswith("double") else quarter_scope_word
    proposed, validated, charts = received_comparison(printed, rule)
    assert [c[0] for c in charts] == [None, 1]
    assert charts[0][1:] == charts[1][1:]
    _, sizes, checks, excluded, mass, scores, odd_words = charts[0]
    assert set(scores) == {"weighted", "distinct", "chosen", "odd", "chosen-odd"}
    previous, cost, stages, digest = public_trace(printed, rule)
    if case == "simple-double":
        assert sizes == {6: 9, 7: 6} and mass == (2, 0)
    if case == "mixed-double":
        assert sizes == {6: 10, 7: 5} and mass == (0, 2)
    if case == "three-hole":
        assert sizes == {4: 2, 5: 1, 7: 3}
    if case == "four-hole":
        assert sizes == {4: 3, 7: 3}
    expected_nearest = 649 if case.endswith("double") else 653
    assert scores["chosen"] == (expected_nearest,)*2 and scores["chosen-odd"] == (1, 1)
    assert stages[1:4] == (0, 0, 0)
    if case.endswith("double"):
        assert previous == cost == 0 and stages == (1, 0, 0, 0, 0)
    else:
        assert previous == (371 if case == "three-hole" else 373)
        assert cost == 1 and digest == odd_words[0] and stages == (2, 0, 0, 0, 4)
    return (case, len(printed), input_digest(printed)[:16], diagnostics, sizes, checks, excluded, mass,
            proposed, validated, scores["chosen"], scores["chosen-odd"], previous, cost, stages, digest[:16])


if __name__ == "__main__":
    for setting in ("simple-double", "mixed-double", "three-hole", "four-hole"):
        for layout in (False, True):
            print("Received common tables and signed public return", *compare(setting, layout), flush=True)
