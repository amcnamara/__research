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
from check_weighted_majority_on_one_joined_signed_sat_print import (
    diagnostic_frames, literal_loss, switched_source,
)
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import (
    FiveNeighborSource, repeated_pair_triangle_words,
)


def five_neighbor_clauses():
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
    source = FiveNeighborSource(Counter(rows))
    assert len(source.cells) == len(source.active) == 21
    assert source.cost(majority_word(rows)) == source.conditional_word()[1] == 1
    assert source.fit().loss == 0
    return rows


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
        word, cost = odd.numbered_odd_character_word(printed, 4)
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
        for result in odd.numbered_calibrated_character_pairs(printed):
            center = result.centers["weighted"]
            old_loss = sum(n for row, n in result.packet.counts.items()
                           if all(center[abs(v)] == (v < 0) for v in row))
            scores, digests = {}, {}
            for name, pair in result.readouts.items():
                scores[name] = tuple(literal_loss(printed, word) for word, _ in pair)
                assert scores[name] == tuple(cost for _, cost in pair)
                digests[name] = tuple(word_digest(word) for word, _ in pair)
            recognized.append((result.length, len(center), old_loss, scores, digests))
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


def compare(family, copies):
    if family == "five-neighbor":
        frames, support = diagnostic_frames(False, marker_rows=five_neighbor_clauses(), scoring_repeats=3)
    else:
        frames, support = diagnostic_frames(family == "missed-majority")
    ordinary = switched_source(frames, copies)
    pivots = len(ordinary)//30
    reports = []
    for decorated in (False, True):
        printed = printed_rows(ordinary, decorated)
        proposed, valid, charts, direct = receive(printed)
        assert charts
        if copies == 1:
            assert valid == (1,) and [row[0] for row in charts] == [None, 1]
            expected = {"five-neighbor": (1, 966, 0), "missed-majority": (2, 328, 1),
                        "satisfied-majority": (0, 0, 0)}[family]
            for _, _, loss, scores, _ in charts:
                old, nearest, product = expected
                assert (loss, scores["weighted"], scores["odd"]) == (old, (nearest,)*2, (product,)*2)
                assert 16*product < 45*pivots
                if old:
                    assert 16*nearest > 45*pivots
            if family == "five-neighbor":
                assert direct[:2] == (973, (2, 4, 1, 0, 0))
                five_neighbor_rivals(printed)
            else:
                assert direct[:2] == (0, (1, 0, 0, 0, 0))
        reports.append((len(printed), input_digest(printed), proposed, valid, charts, direct))
    return family, copies, pivots, support, reports


if __name__ == "__main__":
    for name, copies in (("missed-majority", 1), ("satisfied-majority", 1),
                         ("five-neighbor", 1), ("missed-majority", 4)):
        print(compare(name, copies), flush=True)
