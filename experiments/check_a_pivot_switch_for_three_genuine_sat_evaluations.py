"""A supported three-copy packet on which only reoptimizing the majority passes."""

import json
import sys
from itertools import product
from pathlib import Path
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import majority_word, transversal_triples
from check_opposite_pivot_words_on_balanced_pooled_stars import retain_words
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from high_girth_tables_for_balanced_pivot_sources import optimal_word, ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word, lift_literal_word
from self_dual_readouts_of_three_numbered_sat_evaluations import numbered_slot_readouts
from three_nearest_evaluations_on_numbered_sat_banks import (
    nearest_numbered_word, numbered_slot_words, ordered_slot_exteriors, repaired_corners,
)


def port_values(bank, slot, pivotal):
    forced_index = slot % 3
    values = [(slot // 3) % 2] * 3
    values[forced_index] = 0
    if bank and pivotal:
        values[(forced_index+1) % 3] = 0
        values[(forced_index+2) % 3] = 1
    return values


def supported_packet(*, pivotal, include_second_frame=False):
    scopes = [tuple(v+1 for v in scope) for scope in transversal_triples()]
    bad = scopes[0]
    old = [tuple(-v for v in bad)] + scopes[1:]
    center = majority_word(old)
    assert literal_score(old, center) == 1 and all(center.values())
    perfect = center | {bad[0]: 0}
    assert literal_score(old, perfect) == 0
    alternatives = [next(scope for scope in scopes[1:] if site in scope) for site in bad]
    frame, readings = [], [{} for _ in range(5)]
    rng = Random(44173)
    for row in range(30):
        bank, slot = divmod(row, 15)
        forced_index = slot % 3
        selected = [bad if (k == forced_index) == bool(bank) else alternatives[k] for k in range(3)]
        holes = [7 if scope == bad else 0 for scope in selected]
        sites = [scope.index(bad[k]) for k, scope in enumerate(selected)]
        corners = [repaired_corners(7, {hole}) for hole in holes]
        labels = [sum(corners[k][j] << (3*k) for k in range(3)) for j in range(3)]
        exact = sum(perfect[v] << (3*k+i) for k, scope in enumerate(selected) for i, v in enumerate(scope))
        assert len(set(labels)) == 3
        domain = forced = 0
        for local in product(range(8), repeat=3):
            if any(bit == hole for bit, hole in zip(local, holes, strict=True)):
                continue
            point = sum(bit << (3*k) for k, bit in enumerate(local))
            domain |= 1 << point
            f = int(not all((bit >> k) & 1 for bit, k in zip(local, sites, strict=True)))
            if f == bank:
                forced |= 1 << point
        assert domain.bit_count() == 343 and 0 < forced < domain
        assert [bool(forced >> p & 1) for p in labels] == [i == forced_index for i in range(3)]
        assert (domain >> exact) & 1 and bool(forced >> exact & 1) == bool(bank)
        # The two other bits agree in the center bank. In the other bank they can be
        # opposites, making the forced coordinate pivotal for the majority.
        values = port_values(bank, slot, pivotal)
        first = rng.getrandbits(512) & domain
        for p, value in zip(labels, values, strict=True):
            first = (first & ~(1 << p)) | (value << p)
        second = first ^ forced
        if include_second_frame:
            alternate = (domain ^ first, second) if slot % 2 else (first, domain ^ second)
            assert alternate[0] ^ alternate[1] == domain ^ forced
            for p in labels:
                assert bool((alternate[0] ^ alternate[1]) >> p & 1) == bool(not (forced >> p & 1))
        for side, mask in enumerate((first, second)):
            site = 2*row + side + 1
            display_negative = rng.randrange(2)
            folded = min(mask, domain ^ mask)
            gauge = display_negative ^ (folded != mask)
            frame.append(-site if display_negative else site)
            true = [gauge ^ ((folded >> p) & 1) for p in labels]
            for i, value in enumerate(true):
                readings[i][site] = value
            readings[3][site] = int(sum(true) >= 2)
            readings[4][site] = gauge ^ ((folded >> exact) & 1)
            assert [value ^ display_negative for value in true] == [((mask >> p) & 1) for p in labels]
    frames = [tuple(frame), tuple(-lit for lit in frame)]
    if include_second_frame:
        other = []
        for old_slot in (*range(15, 30), *range(15)):
            a, b = frame[2*old_slot:2*old_slot+2]
            other.extend((-a, b) if (old_slot % 15) % 2 else (a, -b))
        frames.extend((tuple(other), tuple(-lit for lit in other)))
    lift = SocketLift(frames, 128//len(frames), 64, Random(53419), by_sign=True)
    rows = tuple(ordinary_rows(tuple(lift.materialize())))
    exteriors = [{v: bits[s] for s, cloud in lift.clouds.items() for v in cloud} for bits in readings]
    return rows, exteriors


def score_fibers(archive, *, write=False):
    rows, first = supported_packet(pivotal=True)
    alternate_rows, second = supported_packet(pivotal=False)
    assert rows == alternate_rows and first[3] != second[3]
    reports = []
    for decorated in (False, True):
        printed = [tuple(reversed(row)) for block in print_native(rows, decorated)[2] for row in block]
        Random(82311).shuffle(printed)
        record, mode = record_from_native(printed)
        assert mode == decorated and record.rows == rows
        _, q = next(full_block_quotients(record, [64]))
        assert len({q.coordinates[v][0] for v in first[0]}) == 60
        stars = {star.pivot: rows[30*j:30*j+30] for j, star in enumerate(record.stars)}
        names = {abs(lit): abs(lit) for row in printed for lit in row}
        costs = []
        for words in (first, second):
            scores = []
            for j, bits in enumerate(words):
                fixed = int(j == 4)
                framed = {}
                for v, bit in bits.items():
                    site, switch = q.coordinates[v]
                    assert framed.setdefault(site, bit ^ switch) == bit ^ switch
                orientations = []
                for flip in (0, 1):
                    exterior = {v: bits[v] ^ flip for v in bits}
                    raw = exterior | dict.fromkeys(stars, fixed)
                    fixed_word = lift_literal_word(printed, rows, mode, names, raw, literal_score(rows, raw))
                    best_word = complete_literal_word(printed, rows, mode, names, stars, exterior)
                    for full, cost in (fixed_word, best_word):
                        assert full.keys() == names.keys() and literal_score(printed, full) == cost
                    orientations.append((fixed_word[1], best_word[1]))
                assert orientations[0] == orientations[1]
                scores.append(orientations[0])
            costs.append(scores)
        assert costs[0] == [(640, 576)]*3 + [(960, 0), (0, 0)]
        assert costs[1] == [(640, 640)]*3 + [(960, 960), (0, 0)]
        seen = []
        for length, exteriors in ordered_slot_exteriors(record):
            inferred = [complete_literal_word(printed, rows, mode, names, stars, exterior)
                        for exterior in exteriors]
            assert all(literal_score(printed, full) == value for full, value in inferred)
            seen.append((length, tuple(value for _, value in inferred)))
            if length == 64:
                assert exteriors == tuple(first[:4])
        assert any(scores == (576, 576, 576, 0) for _, scores in seen)
        public = numbered_slot_words(printed)
        assert public.length == 2 and public.tested_lengths == (2,)
        saved = {}
        for label, pair, expected in zip(("single_1", "single_2", "single_3", "majority"),
                                         public.readouts, (576, 576, 576, 0), strict=True):
            literal = tuple(literal_score(printed, full) for full, _ in pair)
            assert literal == (expected, expected) == tuple(cost for _, cost in pair)
            saved[label] = (tuple(full for full, _ in pair), literal)
        entry = archive.setdefault("decorated" if mode else "bare", {})
        retain_words(printed, saved, entry, write=write)
        reports.append((len(printed), len(stars), costs, seen, public.tested_lengths))
    return reports


def public_xor(record, printed, mode, public):
    """Xor the three received exterior assignments and optimize every pivot and private site."""
    stars = {s.pivot: record.rows[30*j:30*j+30] for j, s in enumerate(record.stars)}
    variables = {abs(lit) for row in record.rows for lit in row[1:]}
    ids = {abs(lit): abs(lit) for row in printed for lit in row}
    out = []
    for orientation in (0, 1):
        first, second, third = (pair[orientation][0] for pair in public.readouts[:3])
        exterior = {v: first[v] ^ second[v] ^ third[v] for v in variables}
        full, cost = complete_literal_word(printed, record.rows, mode, ids, stars, exterior)
        assert full.keys() == ids.keys() and literal_score(printed, full) == cost
        out.append((full, cost))
    return tuple(out)


def second_frame_comparison(archive, *, write=False):
    rows, latent = supported_packet(pivotal=True, include_second_frame=True)
    pairs = [(a, b) for _, a, b in rows]
    assert parity_error(pairs, forest_word(pairs)) == 1920
    table_costs = (448, 320, 320, 448, 320, 448, 448, 0, 0, 448, 448, 320, 448, 320, 320, 448)
    reports = []
    for is_decorated in (False, True):
        printed = [tuple(reversed(row)) for block in print_native(rows, is_decorated)[2] for row in block]
        Random(82311).shuffle(printed)
        record, mode = record_from_native(printed)
        assert mode == is_decorated and record.rows == rows and len(record.stars) == 128
        public = numbered_slot_words(printed)
        xor = public_xor(record, printed, mode, public)
        assert public.tested_lengths == (2,)
        first_length, tables = numbered_slot_readouts(printed)
        assert first_length == public.length and tables.scores == table_costs and tables.best_table() == 7
        for table, expected in enumerate(table_costs):
            assert literal_score(printed, tables.word(table)) == expected
        for _, exteriors in ordered_slot_exteriors(record):
            xor_bits = {v: exteriors[0][v] ^ exteriors[1][v] ^ exteriors[2][v] for v in exteriors[0]}
            assert literal_score(rows, optimal_word(rows, xor_bits)) == 448
        old, old_cost = nearest_numbered_word(printed)
        assert literal_score(printed, old) == old_cost == 448
        ids = {abs(lit): abs(lit) for row in printed for lit in row}
        stars = {s.pivot: rows[30*i:30*i+30] for i, s in enumerate(record.stars)}
        costs = []
        retained = {}
        for label, pair, expected, ex in zip(("single_1", "single_2", "single_3", "majority", "xor"),
                                              (*public.readouts, xor), (448, 448, 448, 0, 448),
                                              (*latent[:4], {v: latent[0][v] ^ latent[1][v] ^ latent[2][v]
                                                            for v in latent[0]}), strict=True):
            fixed = []
            for orientation, (full, cost) in enumerate(pair):
                assert cost == expected == literal_score(printed, full)
                assert all(full[v] == bit ^ orientation for v, bit in ex.items())
                raw = {v: bit ^ orientation for v, bit in ex.items()} | dict.fromkeys(stars, 0)
                pinned, price = lift_literal_word(printed, rows, mode, ids, raw, literal_score(rows, raw))
                assert literal_score(printed, pinned) == price
                fixed.append(price)
            assert fixed[0] == fixed[1]
            costs.append((fixed[0], expected))
            retained[label] = (tuple(full for full, _ in pair), (expected, expected))
        for orientation in (0, 1):
            exact = {v: bit ^ orientation for v, bit in latent[4].items()}
            full, cost = complete_literal_word(printed, rows, mode, ids, stars, exact)
            assert cost == literal_score(printed, full) == 0
        assert costs == [(480, 448)]*3 + [(960, 0), (480, 448)]
        entry = archive.setdefault("second_frame_decorated" if mode else "second_frame_bare", {})
        retain_words(printed, retained, entry, write=write)
        reports.append((len(printed), public.tested_lengths, costs))
    return reports


if __name__ == "__main__":
    path = Path(__file__).with_name("three_nearest_sat_slot_words.json")
    write = sys.argv[1:] == ["--write-words"]
    if sys.argv[1:] and not write:
        raise SystemExit("usage: check_a_pivot_switch_for_three_genuine_sat_evaluations.py [--write-words]")
    archive = {} if write else json.loads(path.read_text())
    print("Two semantic histories and the one-argument public entry", score_fibers(archive, write=write))
    print("Same public reader and exterior XOR on the added signed frame", second_frame_comparison(archive, write=write))
    if write:
        path.write_text(json.dumps(archive, indent=2, sort_keys=True) + "\n")
