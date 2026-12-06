"""Read the signed archive's named words back against regenerated literal row streams."""

import base64
import hashlib
import json
from pathlib import Path
from unittest.mock import patch
import zlib

import numpy as np

import check_complete_words_on_a_hidden_two_sheet_sat_prism as packet
from check_signed_three_state_phases_through_scrambled_prism_covers import protected_cover


ARCHIVE = Path(__file__).with_name("complete_three_state_words_on_a_hidden_odd_sat_prism.json")


def score_rows(rows, word):
    loss = 0
    for start in range(0, len(rows), 131_072):
        block = rows[start:start + 131_072]
        true = word[np.abs(block)] != (block < 0)
        loss += int(np.count_nonzero(~true.any(axis=1)))
    return loss


def unpack(payload, sites):
    bits = np.unpackbits(np.frombuffer(payload, dtype=np.uint8), bitorder="little")
    assert sites <= len(bits) < sites + 8 and not bits[sites:].any()
    return np.concatenate((np.zeros(1, dtype=np.uint8), bits[:sites]))


def replay():
    saved = json.loads(ARCHIVE.read_text())
    raw_record = saved["raw"]
    _, work = packet.work_from_rows(protected_cover(1))
    raw = packet.hide_raw_array(packet.print_ring_array(packet.split_work(work)), 5251931)
    del work
    assert len(raw) == raw_record["clauses"] == 14_895_000
    digest = hashlib.sha256(raw.astype("<i4", copy=False).data).hexdigest()
    assert digest == raw_record["sha256_signed_little_endian_i32_rows"]
    sites = raw_record["sites"]
    assert sites == 8_937_000 and int(np.abs(raw).max()) == sites
    words = {}
    for name, record in raw_record["words"].items():
        packed = zlib.decompress(base64.b64decode(record["packed_little_endian_zlib_base64"], validate=True))
        word = unpack(packed, sites)
        count = score_rows(raw, word)
        assert count == record["unsatisfied"] == {"typed": 0, "previous": 1, "color": 235}[name]
        words[name] = word
        print("raw", name, count, digest, flush=True)
    ring = packet.read_raw_array(raw)
    del raw
    # Decode the nomination flags to find the same failed rows without rerunning
    # the old selector or taking its failed-index list on trust.
    failed = {name: np.flatnonzero(~(word[ring.z] ^ ring.flip_z).any(axis=1))
              for name, word in words.items()}
    assert {k: len(v) for k, v in failed.items()} == {"typed": 0, "previous": 1, "color": 235}
    models = {}
    for name in ("previous", "color"):
        site, model = packet.target_models(ring, words, failed, name)
        assert site == saved["sites"][name]
        models[name] = model

    records = saved["native"]
    layouts = {}
    calls = 0

    def check_word(printed, actual, expected):
        nonlocal calls
        # The constructor emits all keys for one layout in archive insertion order.
        fmt = "bare" if len(printed) == 9120 else "decorated"
        assert len(printed) == {"bare": 9120, "decorated": 12000}[fmt]
        if fmt not in layouts:
            h = hashlib.sha256()
            for row in printed:
                h.update((" ".join(map(str, row)) + " 0\n").encode())
            layouts[fmt] = np.asarray(printed, dtype=np.int32), h.hexdigest()
        rows, digest = layouts[fmt]
        assert np.array_equal(rows, printed)
        key = list(records)[calls % len(records)]
        record = records[key][fmt]
        assert record["signed_clause_sha256"] == digest
        full = unpack(bytes.fromhex(record["word_hex"]), record["max_site"])
        ids = np.unique(np.abs(rows))
        assert set(map(int, ids)) == actual.keys() and len(actual) == record["sites"]
        assert all(full[v] == bit for v, bit in actual.items())
        loss = score_rows(rows, full)
        assert loss == expected == record["unsatisfied"]
        if key.startswith(("previous", "color")) and "truncated" not in key:
            assert loss == (56 if key.endswith("0") else 64)
        else:
            assert loss == 0
        calls += 1
        return record

    with patch.object(packet, "record_signed_word", check_word):
        assert packet.native_packet(models) == records
    assert calls == 30
    print("native", calls, "full words", len(records) * (9120 + 12000),
          "clause evaluations", {k: v[1] for k, v in layouts.items()}, flush=True)


if __name__ == "__main__":
    replay()
