"""Hold a received old center fixed and directly count failures of both complete right sections."""

from collections import Counter
from contextlib import ExitStack
from hashlib import sha256
from struct import pack
from unittest.mock import patch

import odd_right_characters_from_recovered_signed_sat_domains as odd
import reading_folded_sat_domains_after_support_erasing_trims as signed
import reading_signed_sat_multiplicities_with_two_calibrated_banks as calibrated
import reading_union_labels_on_punctured_folded_sat_scopes as union
from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from check_equal_signed_frame_support_with_different_sat_majorities import split_occurrence_names
from check_weighted_majority_on_one_joined_signed_sat_print import (
    diagnostic_frames, literal_loss, switched_source,
)
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_source
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import (
    FiveNeighborSource, repeated_pair_old_word, repeated_pair_triangle_words,
)


def five_neighbor_clauses(*, crossed=False):
    """One repeated pair incurs the majority's only error on a connected 21-cell source."""
    rows = []
    for i in range(21):
        pair = 22 + 2*i, 23 + 2*i
        if i == 0:
            neighbors = list(range(1, 6))
        else:
            neighbors = [-(1 + (i-1)//4)] + [6 + (4*(i-1)+j) % 16 for j in range(4)]
        for corner, singleton in zip((0, 1, 2, 3, 3), neighbors, strict=True):
            p, q = pair
            rows.append((singleton, -p if corner & 1 else p, -q if corner & 2 else q))
    if crossed:
        singleton, p, q = rows[9]
        rows[9] = -singleton, p, q
    source = FiveNeighborSource(Counter(rows))
    assert len(source.cells) == len(source.active) == 21
    assert source.cost(majority_word(rows)) == source.conditional_word()[1] == 1
    assert source.fit().loss == int(crossed)
    return rows


def crossed_pair_frames():
    """Choose the *producer's* numbering so the original pair fitter misses a clause."""
    rows = five_neighbor_clauses(crossed=True)
    frames, support = diagnostic_frames(False, marker_rows=rows, scoring_repeats=3)
    markers, _, _, owners = triangle_inventory(rows, 3726, include_owners=True)
    assert frames[:len(markers)] == tuple(markers)
    pairs = {v: markers[2*i:2*i+2] for i, v in enumerate(owners)}
    donor = owners[support[-1]-1]
    assert donor in (22, 23)
    order = sorted(pairs, key=lambda v: (0 if v == donor else 1 if v > 21 else 2, v))
    # The received old site gauge is determined by the earlier unsigned edge of
    # its two banks. Give one private pad from the second bank a small number.
    occurrences = Counter(abs(x) for a, _ in pairs.values() for x in a)
    first = [next(abs(x) for x in a[30:] if occurrences[abs(x)] == 1)
             for a, _ in pairs.values()]
    names = {abs(x) for a in frames for x in a}
    new = {v: i for i, v in enumerate(first + sorted(names-set(first)), 1)}
    ordered = [a for v in order for a in pairs[v]] + list(frames[len(markers):])
    return tuple(tuple(new[abs(x)] if x > 0 else -new[abs(x)] for x in a)
                 for a in ordered), support


def input_digest(printed):
    digest = sha256()
    for row in printed:
        digest.update(pack(">I", len(row)))
        digest.update(pack(f">{len(row)}i", *row))
    return digest.hexdigest()


def word_digest(word):
    digest = sha256()
    for v, b in sorted(word.items()):
        digest.update(pack(">IB", v, b))
    return digest.hexdigest()


def trace_complete_entry(printed):
    counters = Counter()
    def counter(module, name):
        original = getattr(module, name)
        def wrapped(*args, **kwargs):
            counters[name] += 1
            return original(*args, **kwargs)
        return wrapped

    stages = ((union, "named_two_sat"), (signed, "remove_indices"),
              (odd, "closest_numbered_word"), (odd, "punctured_domain_relations"),
              (odd, "recovered_odd_exterior"))
    with ExitStack() as stack:
        for module, name in stages:
            stack.enter_context(patch.object(module, name, counter(module, name)))
        word, cost = odd.numbered_domain_character_word(printed, 4)
    assert cost == literal_loss(printed, word)
    return cost, tuple(counters[name] for _, name in stages), word_digest(word)


def receive(printed):
    """The receiver gets only the numbered signed clauses, including all private helpers."""
    proposed, valid, recognized = [], [], []
    full_block_quotients = calibrated.full_block_quotients
    def traced(record, lengths):
        proposed.extend(lengths)
        for length, quotient in full_block_quotients(record, proposed):
            valid.append(length)
            yield length, quotient

    with patch.object(calibrated, "full_block_quotients", traced):
        for result in odd.numbered_calibrated_character_pairs(printed, old_word=repeated_pair_old_word):
            center = result.centers["weighted"]
            old = {rule: (sum(n for row, n in result.packet.counts.items()
                              if all(w[abs(v)] == (v < 0) for v in row)), word_digest(w))
                   for rule, w in result.centers.items()}
            scores, digests = {}, {}
            for name, pair in result.readouts.items():
                scores[name] = tuple(literal_loss(printed, word) for word, _ in pair)
                assert scores[name] == tuple(cost for _, cost in pair)
                digests[name] = tuple(word_digest(word) for word, _ in pair)
            recognized.append((result.length, len(center), old, scores, digests))
    return tuple(proposed), tuple(valid), recognized, trace_complete_entry(printed)


def five_neighbor_rivals(printed):
    earlier = numbered_bank_pair(printed)
    bank_scores = tuple(literal_loss(printed, w) for w in earlier.words)
    assert earlier.costs == bank_scores == (27, 27)
    assert repeated_pair_triangle_words(printed) is None
    centers = {"pair": lambda c: FiveNeighborSource(c).fit().word,
               "conditional": lambda c: FiveNeighborSource(c).conditional_word()[0]}
    for chart in calibrated.numbered_occurrence_comparisons(printed, additional_centers=centers):
        for name in centers:
            assert all(any(chart.centers[name][abs(v)] != (v < 0) for v in row)
                       for row in chart.packet.counts)
            assert tuple(literal_loss(printed, w) for w, _ in chart.readouts[name]) == (0, 0)
    return bank_scores


def insufficient_four_copy_rank():
    frames, _ = diagnostic_frames(True)
    ordinary = switched_source(frames, 4)
    old_types = {abs(v) for frame in frames for v in frame}
    physical = {abs(v) for row in ordinary for v in row[1:]}
    independent_differences = 3*len(frames)
    assert (len(old_types), len(physical), independent_differences) == (623, 2580, 258)
    assert independent_differences < len(physical) - len(old_types)
    assert not list(full_block_quotients(record_source(ordinary), (4,)))
    return len(physical) - len(old_types), independent_differences


def traced_selection(printed, charts, direct):
    accepted = []
    lookups = Counter()
    read = odd.numbered_calibrated_character_pairs
    assemble = odd.recovered_odd_exterior
    def observe(*args, **kwargs):
        for chart in read(*args, **kwargs):
            accepted.append(chart.length)
            yield chart

    def trace_lookup(*args, repetitions):
        lookups[repetitions] += 1
        return assemble(*args, repetitions=repetitions)

    with patch.object(odd, "numbered_calibrated_character_pairs", observe), \
         patch.object(odd, "recovered_odd_exterior", trace_lookup):
        word, cost = odd.numbered_odd_character_word(printed, 4)
    best, digest, method = direct[0], direct[2], ("complete",)
    for length, _, _, scores, digests in charts:
        if length not in accepted:
            continue
        for name in ("chosen-odd", "chosen", "odd", "weighted", "distinct", "matched"):
            for orientation, value in enumerate(scores.get(name, ())):
                if value < best:
                    best, digest, method = value, digests[name][orientation], (name, length, orientation)
    assert literal_loss(printed, word) == cost == best and word_digest(word) == digest
    assert set(lookups) == ({1} if accepted else set())
    return cost, method, tuple(accepted), dict(lookups)


def compare(family, copies):
    if family == "five-neighbor":
        frames, support = diagnostic_frames(False, marker_rows=five_neighbor_clauses(), scoring_repeats=3)
    elif family == "crossed-pair":
        frames, support = crossed_pair_frames()
    else:
        frames, support = diagnostic_frames(family == "missed-majority")
    if copies == 1:
        ordinary = switched_source(frames, 1)
    elif copies == 4:
        ordinary, _ = split_occurrence_names(frames)
    else:
        raise ValueError("the registered fixtures have one copy or four withheld name splits")
    pivots = len(ordinary)//30
    reports = []
    for decorated in (False, True):
        printed = printed_rows(ordinary, decorated)
        proposed, valid, charts, direct = receive(printed)
        assert charts
        selection = traced_selection(printed, charts, direct)
        assert selection[0] == min(
            [direct[0]] + [value for _, _, _, scores, _ in charts
                           for pair in scores.values() for value in pair])
        if family == "crossed-pair":
            assert valid == (1,) and [row[0] for row in charts] == [None, 1]
            for _, _, old, scores, _ in charts:
                assert old["chosen"][0] == old["weighted"][0] == 1
                assert scores["chosen"] == (967, 967) and scores["chosen-odd"] == (2, 2)
            assert direct[:2] == (977, (2, 4, 1, 0, 0))
            assert selection == (2, ("chosen-odd", None, 0), (None, 1), {1: 4})
            earlier = numbered_bank_pair(printed)
            assert tuple(literal_loss(printed, w) for w in earlier.words) == (16, 16)
            assert repeated_pair_triangle_words(printed) is None
        elif copies == 1:
            assert valid == (1,) and [row[0] for row in charts] == [None, 1]
            expected = {"five-neighbor": (1, 966, 0), "missed-majority": (2, 328, 1),
                        "satisfied-majority": (0, 0, 0)}[family]
            for _, _, centers, scores, _ in charts:
                old, nearest, product = expected
                assert (centers["weighted"][0], scores["weighted"], scores["odd"]) == (
                    old, (nearest,)*2, (product,)*2)
                assert 16*product < 45*pivots
                if old:
                    assert 16*nearest > 45*pivots
            if family == "five-neighbor":
                assert direct[:2] == (973, (2, 4, 1, 0, 0))
                five_neighbor_rivals(printed)
            else:
                assert direct[:2] == (0, (1, 0, 0, 0, 0))
        else:
            assert valid == (2, 4, 1) and [row[0] for row in charts] == [4]
            scores = charts[0][3]
            assert (charts[0][2]["weighted"][0], scores["weighted"], scores["odd"]) == (
                2, (1312, 1312), (4, 4))
            assert scores["matched"] == (0, 0) and direct[:2] == (824, (2, 12, 1, 0, 0))
        reports.append((len(printed), input_digest(printed), proposed, valid, charts, direct, selection))
    return family, copies, pivots, support, reports


if __name__ == "__main__":
    print("regular four-copy rank requirement and available differences", insufficient_four_copy_rank(),
          flush=True)
    for name, copies in (("missed-majority", 1), ("satisfied-majority", 1),
                         ("five-neighbor", 1), ("missed-majority", 4), ("crossed-pair", 1)):
        print(compare(name, copies), flush=True)
