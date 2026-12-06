"""Recover both P162 charts from serialized clauses and identify the returned native words."""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from struct import Struct
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

import odd_right_characters_from_recovered_signed_sat_domains as odd
import reading_signed_sat_multiplicities_with_two_calibrated_banks as banks
import reading_union_labels_on_punctured_folded_sat_scopes as punctured
from check_blind_frame_transport_on_the_two_link_sat_prints import LiteralFile
from optimized_pivot_prices_for_odd_sat_characters import minority_word


SIGNED = Struct(">iiii")
MANIFEST = {
    "1cc1049af3da3c79": ("simple", 92340), "3ded320f7b96666f": ("simple", 121500),
    "5a7fd1f37cec614a": ("mixed", 92340), "642c8b0721150212": ("mixed", 121500),
}


def emit(folder):
    from check_received_common_sat_tables_with_several_forbidden_corners import finite_input
    for variant, layout in product(("simple-double", "mixed-double"), (False, True)):
        rows, _ = finite_input(variant, layout)
        data = b"".join(SIGNED.pack(3, *row) for row in rows)
        digest = sha256(data).hexdigest()
        assert MANIFEST[digest[:16]] == (variant.split("-")[0], len(rows))
        (folder / (digest + ".be")).write_bytes(data)


def check_common_points(packet, chosen, totals):
    axes = {row: tuple(sorted(map(abs, row))) for row in packet.counts}
    holes = defaultdict(set)
    for row, sites in axes.items():
        holes[sites].add(tuple(int(-v in row) for v in sites))
    _, relations, padding = odd.calibrated_right_tables(packet)
    observed = set()
    expected = dict(padding)
    sizes = Counter()
    incompatible = Counter()
    for raw, labels in relations:
        scope = tuple(raw)
        assert scope not in observed
        observed.add(scope)
        assert set(labels) == set(product((0, 1), repeat=3))-holes[scope]
        ref = tuple(chosen[v] for v in scope)
        labels_by_id = {sum(b << j for j, b in enumerate(point)): values for point, values in labels.items()}
        target = sum(b << j for j, b in enumerate(ref))
        if ref not in holes[scope]:
            selected = (target,)
        elif len(holes[scope]) == 1:
            selected = tuple(target ^ delta for delta in (1, 2, 3))
        else:
            selected = next(s for s in combinations(sorted(labels_by_id), 3) if s[0] ^ s[1] ^ s[2] == target)
        if ref in holes[scope]:
            incompatible[len(holes[scope])] += sum(w for row, w in packet.counts.items() if axes[row] == scope)
        sizes[len(labels)] += 1
        roster = set(labels_by_id[selected[0]])
        assert expected.keys().isdisjoint(roster)
        for point, values in labels.items():
            assert values.keys() == roster
            table = dict(zip(scope, point))
            for row, edges in packet.triangles:
                if axes[row] != scope:
                    continue
                for (a, b), inc in edges:
                    if table[inc.owner] == inc.bank:
                        assert values[a] ^ values[b] == inc.parity
                        totals["conditional triangle signs"] += 1
            for (a, b), row, v, bank, parity in packet.probes:
                if axes[row] == scope:
                    assert values[a] ^ values[b] == parity ^ (table[v] != bank)
                    totals["recovered probe signs"] += 1
        for v in roster:
            expected[v] = sum(labels_by_id[k][v] for k in selected) % 2
    assert observed == holes.keys()
    return expected, sizes, incompatible


def receive(data):
    digest = sha256(data).hexdigest()
    rows = tuple((a, b, c) for n, a, b, c in SIGNED.iter_unpack(data) if n == 3)
    assert len(data) == SIGNED.size * len(rows)
    original = LiteralFile(np.array(rows, dtype="<i4").tobytes())
    coords = {}
    totals = Counter()
    read = banks.read_packet
    def capture(stars, coordinates):
        packet = read(stars, coordinates)
        sites = {abs(v) for rows in stars.values() for _, a, b in rows for v in (a, b)}
        coords[id(packet)] = {v: coordinates[v] for v in sites}
        return packet

    recognized = []
    with patch.object(banks, "read_packet", capture):
        for chart in odd.numbered_calibrated_character_pairs(rows, old_word=minority_word):
            recognized.append(chart.length)
            chosen, sizes, incompatible = check_common_points(chart.packet, chart.centers["chosen"], totals)
            sites = coords.pop(id(chart.packet))
            physical = {v: chosen[w] ^ d for v, (w, d) in sites.items()}
            for rule, loss in (("chosen", 649), ("chosen-odd", 1)):
                for flip, (word, claimed) in enumerate(chart.readouts[rule]):
                    if rule == "chosen-odd":
                        assert all(word[v] == b ^ flip for v, b in physical.items())
                        totals["verified physical product bits"] += len(physical)
                    assert original.score(word)[0] == claimed == loss
                    totals["full literal row evaluations"] += len(rows)
                    totals["complete words"] += 1
            assert (dict(sizes), dict(incompatible)) in (
                ({6: 9, 7: 6}, {1: 2}), ({6: 10, 7: 5}, {2: 2}))
    assert recognized == [None, 1]
    # This separate call is the ordinary combined public entry with the same old-word callback.
    with patch.object(punctured, "named_two_sat", wraps=punctured.named_two_sat) as binary, \
         patch.object(odd, "numbered_calibrated_character_pairs", wraps=odd.numbered_calibrated_character_pairs) as later, \
         patch.object(odd, "recovered_odd_exterior", wraps=odd.recovered_odd_exterior) as assembled:
        word, price = odd.numbered_odd_character_word(rows, 4, old_word=minority_word, occurrence_weighted=True)
    assert binary.call_count == 1 and later.call_count == assembled.call_count == 0
    assert original.score(word)[0] == price == 0
    totals["complete words"] += 1
    totals["full literal row evaluations"] += len(rows)
    label, nrows = MANIFEST[digest[:16]]
    assert nrows == len(rows) and (label == "simple") == (incompatible == {1: 2})
    return digest, dict(sizes), dict(incompatible), dict(totals)


if __name__ == "__main__":
    summed = Counter()
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        emit(folder)
        for path in sorted(folder.glob("*.be")):
            digest, counts, paid, totals = receive(path.read_bytes())
            assert path.stem == digest
            summed.update(totals)
            print("Numbered P162", digest, counts, paid, totals, flush=True)
    print("Complete four-file replay", dict(summed), flush=True)
