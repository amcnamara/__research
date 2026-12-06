"""Follow the observed three parity solutions into full words and score the serialized clauses."""

from collections import Counter, defaultdict
from contextlib import ExitStack
from hashlib import sha256
from pathlib import Path
from struct import iter_unpack
from tempfile import TemporaryDirectory
from unittest.mock import patch
import sys

import numpy as np

# An explicit signed archive can supply the producer and receivers for a historical replay.
if len(sys.argv) > 2 and sys.argv[1] == "--reader-experiments":
    sys.path.insert(0, str(Path(sys.argv[2]).resolve()))
    del sys.argv[1:3]

import odd_right_characters_from_recovered_signed_sat_domains as odd
import reading_signed_sat_multiplicities_with_two_calibrated_banks as calibrated
import reading_union_labels_on_punctured_folded_sat_scopes as union
from check_blind_frame_transport_on_the_two_link_sat_prints import LiteralFile
from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import repeated_pair_old_word


HASHES = {
    "2dce420e43a46606b18c05c88c4a5800cc3cf3720d64ee10d3b8849cb1a6ca2d": (86, 49020),
    "979a06e30df699ed1590b281185ad927f5f670113692ddbc4a439a13e86de874": (86, 64500),
    "260d74aeddb61f3f2ed955ef20bbe67046812aae18d95533f5b4144f26947dc3": (322, 183540),
    "ad2d6f629ff4794b07fe4186aa35c5c1b3919d87c49dbe1a99f4fde98e1bf2b1": (322, 241500),
    "f19d1df731b5df88e05c23eb56071e56bde6bdb26397afe48cb7eeaee7823d2b": ("crossed", 183540),
    "2345e8a3d3ff98132e4cc58beb7bef2e4099f203ba98cd9787816b630e9d94fd": ("crossed", 241500),
    "5bdbebb2d6fa20813e8f25fc6aef3f551ba941ff28418868838371cabcdcb962": (344, 196080),
    "adbe45d320ea10731844322a5f77473e56b41f8bc618632edc7c86bf0ba84ab9": (344, 258000),
}


def emit(folder):
    # Keep the producer independent from the data accepted by receive().
    from check_odd_right_characters_on_two_numbered_sat_prints import (
        crossed_pair_frames, diagnostic_frames, five_neighbor_clauses, printed_rows,
        split_occurrence_names, switched_source,
    )
    for fixture in (86, 322, "crossed", 344):
        if fixture == "crossed":
            frames, _ = crossed_pair_frames()
        elif fixture == 322:
            frames, _ = diagnostic_frames(False, marker_rows=five_neighbor_clauses(), scoring_repeats=3)
        else:
            frames, _ = diagnostic_frames(True)
        ordinary = split_occurrence_names(frames)[0] if fixture == 344 else switched_source(frames, 1)
        for decorated in (False, True):
            printed = printed_rows(ordinary, decorated)
            packed = np.full((len(printed), 4), 3, dtype=">i4")
            packed[:, 1:] = printed
            data = packed.tobytes()
            digest = sha256(data).hexdigest()
            assert HASHES[digest] == (fixture, len(printed))
            (folder / (digest + ".be")).write_bytes(data)


def verify_points(packet, center, evaluations, totals):
    acquired = len(evaluations)
    assert acquired in (1, 3, 7)
    names = defaultdict(set)
    for row, edges in packet.triangles:
        for edge, _ in edges:
            names[row].update(edge)
    for edge, row, _, _, _ in packet.probes:
        names[row].update(edge)
    right_bits = {}
    max_size = 0
    for row in packet.counts:
        axes = sorted(map(abs, row))
        corner = sum(center[v] << j for j, v in enumerate(axes))
        forbidden = sum(((-v) in row) << j for j, v in enumerate(axes))
        points = [read[row] for read, _ in evaluations]
        expected = [corner ^ step for step in (1, 2, 3)] if corner == forbidden else [corner]
        max_size = max(max_size, len(expected))
        if acquired == 7:
            assert set(points) == set(range(8)) - {forbidden}
            used = [points.index(p) for p in expected]
        else:
            assert points == [expected[i % len(expected)] for i in range(acquired)]
            used = list(range(acquired))
        combined = 0
        for i in used:
            combined ^= points[i]
        assert forbidden not in points and combined == corner
        assert right_bits.keys().isdisjoint(names[row])
        for v in names[row]:
            right_bits[v] = sum(evaluations[i][1][v] for i in used) % 2
        totals["declared corners"] += len(points)
    for edge, _ in packet.padding:
        for v in edge:
            assert v not in right_bits
            observed = {saved[v] for _, saved in evaluations}
            assert len(observed) == 1
            right_bits[v] = observed.pop()
    assert all(saved.keys() == right_bits.keys() for _, saved in evaluations)
    assert acquired == 7 or acquired == max_size
    for read, saved in evaluations:
        for row, edges in packet.triangles:
            for (a, b), incidence in edges:
                j = sorted(map(abs, row)).index(incidence.owner)
                if (read[row] >> j) & 1 == incidence.bank:
                    assert saved[a] ^ saved[b] == incidence.parity
                    totals["active triangle equations"] += 1
        for (a, b), row, v, side, target in packet.probes:
            bit = (read[row] >> sorted(map(abs, row)).index(v)) & 1
            assert saved[a] ^ saved[b] == target ^ bit ^ side
            totals["affine probe equations"] += 1
        for (a, b), target in packet.padding:
            assert saved[a] ^ saved[b] == target
            totals["padding equations"] += 1
    return max_size, right_bits


def scored_chart_words(printed, literal, totals):
    original_read = calibrated.read_packet
    original_solve = odd.exterior_at_received_bits
    original_section = odd.calibrated_odd_exterior
    coordinates = {}
    observations = {}
    ongoing = []

    def capture_coordinates(stars, coords):
        packet = original_read(stars, coords)
        coordinates[id(packet)] = dict(coords)
        return packet

    def capture_solution(packet, bit):
        saved = original_solve(packet, bit)
        points = {row: sum(bit(row, v) << j for j, v in enumerate(sorted(map(abs, row))))
                  for row in packet.counts}
        ongoing.append((points, dict(saved)))
        return saved

    def capture_section(packet, center):
        assert not ongoing
        word = original_section(packet, center)
        observations[id(packet), id(center)] = list(ongoing)
        ongoing.clear()
        return word

    record, _ = calibrated.record_from_native(printed)
    sites = {abs(lit) for row in record.rows for lit in row[1:]}
    accepted = []
    product_bits = {}
    with patch.object(calibrated, "read_packet", capture_coordinates), \
         patch.object(odd, "exterior_at_received_bits", capture_solution), \
         patch.object(odd, "calibrated_odd_exterior", capture_section):
        for chart in odd.numbered_calibrated_character_pairs(printed, old_word=repeated_pair_old_word):
            packet = chart.packet
            coords = coordinates.pop(id(packet))
            losses = {}
            scores = {}
            for nearest, character in (("weighted", "odd"), ("chosen", "chosen-odd")):
                if character not in chart.readouts:
                    continue
                center = chart.centers[nearest]
                old = sum(weight for row, weight in packet.counts.items()
                          if all(center[abs(x)] == (x < 0) for x in row))
                losses[nearest] = old
                segment = observations.pop((id(packet), id(center)))
                size, expected = verify_points(packet, center, segment, totals)
                bits = {v: expected[coords[v][0]] ^ coords[v][1] for v in sites}
                product_bits[chart.length, character] = (size, bits)
                for name in (nearest, character):
                    reports = []
                    for flip, (word, claimed_loss) in enumerate(chart.readouts[name]):
                        if name == character:
                            assert all(word[v] == bit ^ flip for v, bit in bits.items())
                            totals["physical product bits"] += len(bits)
                        loss, failed_digest, _ = literal.score(word)
                        assert loss == claimed_loss
                        reports.append((loss, failed_digest))
                        totals["whole words"] += 1
                        totals["literal clauses"] += len(printed)
                    scores[name] = reports
            accepted.append((chart.length, losses, scores))
    return accepted, product_bits


def complete_entry(printed, literal, totals):
    read = odd.numbered_domain_character_word
    with ExitStack() as stack:
        observed = [stack.enter_context(patch.object(module, name, wraps=getattr(module, name)))
                    for module, name in ((union, "named_two_sat"), (odd, "punctured_domain_relations"),
                                         (odd, "recovered_odd_exterior"))]
        word, cost = read(printed, 4)
    loss, digest, _ = literal.score(word)
    assert loss == cost
    totals["whole words"] += 1
    totals["literal clauses"] += len(printed)
    return cost, tuple(probe.call_count for probe in observed), digest


def actual_selection(printed, literal, product_bits, totals):
    # Retain all tied minimum candidate objects. Object identity distinguishes equal-valued
    # words produced by different callbacks, without modifying the public iteration order.
    domain = odd.numbered_domain_character_word
    calibrated_charts = odd.numbered_calibrated_character_pairs
    candidates = []
    visited = []

    def remember(answer, where):
        if not candidates or answer[1] < candidates[0][0][1]:
            candidates[:] = [(answer, where)]
        elif answer[1] == candidates[0][0][1]:
            candidates.append((answer, where))

    def observe_domain(*args, **kwargs):
        answer = domain(*args, **kwargs)
        remember(answer, ("domain", None, 0))
        return answer

    def observe_charts(*args, **kwargs):
        for chart in calibrated_charts(*args, **kwargs):
            visited.append(chart.length)
            for method, options in chart.readouts.items():
                for orientation, answer in enumerate(options):
                    remember(answer, (method, chart.length, orientation))
            yield chart

    with patch.object(odd, "numbered_domain_character_word", observe_domain), \
         patch.object(odd, "numbered_calibrated_character_pairs", observe_charts):
        selected = odd.numbered_odd_character_word(printed, 4)
    (where,) = [where for candidate, where in candidates if candidate is selected]
    method, length, orientation = where
    word, claimed = selected
    native, _, _ = literal.score(word)
    assert native == claimed
    size = None
    if (length, method) in product_bits:
        size, bits = product_bits[length, method]
        assert all(word[v] == bit ^ orientation for v, bit in bits.items())
        totals["selected physical product bits"] += len(bits)
    totals["whole words"] += 1
    totals["literal clauses"] += len(printed)
    return native, where, size, visited


def receive(data):
    digest = sha256(data).hexdigest()
    rows = np.frombuffer(data, dtype=">i4").reshape(-1, 4)
    assert np.all(rows[:, 0] == 3)
    # The compiler encodes a row length followed by three signed big-endian integers.
    # Decode a second time for the scorer, whose whole-word check knows no SAT gadgets.
    printed = tuple((a, b, c) for _, a, b, c in iter_unpack(">Iiii", data))
    literal = LiteralFile(rows[:, 1:].astype("<i4").tobytes())
    totals = Counter()
    reports, product_bits = scored_chart_words(printed, literal, totals)
    direct = complete_entry(printed, literal, totals)
    choice = actual_selection(printed, literal, product_bits, totals)
    fixture, count = HASHES[digest]
    pivots = 322 if fixture == "crossed" else fixture
    assert len(printed) == count
    assert [entry[0] for entry in reports] == ([4] if fixture == 344 else [None, 1])
    nearest, character = ("chosen", "chosen-odd") if fixture == "crossed" else ("weighted", "odd")
    expected = {86: (2, 328, 1), 322: (1, 966, 0), "crossed": (1, 967, 2), 344: (2, 1312, 4)}[fixture]
    for _, losses, scores in reports:
        assert losses[nearest] == expected[0]
        for name, target in zip((nearest, character), expected[1:]):
            assert [loss for loss, _ in scores[name]] == [target, target]
        assert 16*expected[2] < 45*pivots < 16*expected[1]
    domain_cost = {86: 0, 322: 973, "crossed": 977, 344: 824}[fixture]
    assert direct[:2] == (domain_cost, (1 if fixture == 86 else 2, 0, 0))
    if fixture == "crossed":
        assert choice == (2, ("chosen-odd", None, 0), 3, [None, 1])
    else:
        assert choice[0] == 0
        if fixture == 344:
            assert choice[1] == ("matched", 4, 0)
    bank_scores = []
    if fixture in (322, "crossed"):
        for word in numbered_bank_pair(printed).words:
            loss, _, _ = literal.score(word)
            bank_scores.append(loss)
            totals["whole words"] += 1
            totals["literal clauses"] += len(printed)
        assert bank_scores == ([16, 16] if fixture == "crossed" else [27, 27])
    print(digest, count, reports, "domain reader", direct, "selected", choice,
          "prior bank", bank_scores, dict(totals), flush=True)
    return totals


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--emit":
        emit(Path(sys.argv[2]))
    elif len(sys.argv) >= 3 and sys.argv[1] == "--files":
        for filename in sys.argv[2:]:
            receive(Path(filename).read_bytes())
    elif len(sys.argv) == 1:
        with TemporaryDirectory() as directory:
            emit(Path(directory))
            total = Counter()
            for file in sorted(Path(directory).glob("*.be")):
                total.update(receive(file.read_bytes()))
            print("All eight signed streams", dict(total))
    else:
        raise SystemExit("Use no arguments, --emit DIRECTORY or --files FILE ...")
