"""Independently read shuffled signed triples, score returned bits, and audit the unsigned divisor test."""

import argparse
from collections import Counter
from hashlib import file_digest
from itertools import groupby, product
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_source


INPUT_DIGESTS = {
    "opposite-bare": "85d74f4f682fc9a5059de292650fe122f70ad657e8fe55d2589c46b64196bb4a",
    "opposite-decorated": "da0e2edcdb64aeb01b449a10cf838b1318cde864ad1dbb1a1265ff8ed4d0f8e3",
    "adjacent-bare": "8c0697a0ba9a7373c123cbd329e210da49c9ade46561c457046b657da88ee479",
    "adjacent-decorated": "922a4e506dc4ee5d0d8562f0953f192e41cabc9f9b64f4ab7a118dfdcf2b3c30",
}


def marker_divisor(supports, sequence):
    """Exact unsigned equality-cloud criterion when all distinct supports have a private coordinate."""
    counts = Counter(v for support in supports for v in support)
    residuals = []
    minimum = min(map(len, supports))
    for support in supports:
        private = [v for v in support if counts[v] == 1]
        if not private:
            return None, 0
        minimum = min(minimum, len(private))
        marker = min(private)
        residuals.append(frozenset(support)-{marker})
    runs = groupby(residuals[i] for i in sequence)
    return gcd(*(sum(1 for _ in rows) for _, rows in runs)), minimum


def pair_generated(supports, order, length):
    masks = [sum(1 << v for v in s) for s in supports]
    span = {0}
    for i, index in enumerate(order):
        diff = masks[index] ^ masks[order[i-i % length]]
        span |= {w ^ diff for w in span}
    pairs = {0}
    for w in span:
        if w.bit_count() == 2:
            pairs |= {w ^ z for z in pairs}
    return pairs == span


def marker_controls():
    checks = Counter()
    public = ((4, 5), (4, 6), (5, 6))
    for cores in product(public, repeat=3):
        supports = [frozenset((j, *core)) for j, core in enumerate(cores)]
        for order in product(range(3), repeat=6):
            if len(set(order)) != 3:
                continue
            divisor, _ = marker_divisor(supports, order)
            for length in (1, 2, 3, 6):
                actual = pair_generated(supports, order, length)
                assert actual == (divisor % length == 0)
                checks["accepted" if actual else "rejected"] += 1
    # Same remainder, one private site per support, but a mismatched pairing can still reject.
    supports = [tuple(range(1, 61)), (*range(1, 60), 61)]
    assert marker_divisor(supports, [0, 1]) == (2, 1)
    for change in (False, True):
        rows = []
        for i, support in enumerate(supports):
            sites = list(support)
            if i and change:
                sites[1], sites[3] = sites[3], sites[1]
            rows.extend(((62+i)*(1 if j < 15 else -1), a, b)
                        for j, (a, b) in enumerate(zip(sites[::2], sites[1::2], strict=True)))
        charts = list(full_block_quotients(record_source(rows), [2]))
        assert bool(charts) != change
        if charts:
            assert charts[0][1].coordinates[60] == charts[0][1].coordinates[61]
    no_marker = [(0, 2), (1, 2), (0, 3), (1, 3)]
    assert marker_divisor(no_marker, range(4)) == (None, 0)
    assert pair_generated(no_marker, range(4), 4)
    return dict(checks)


def audit_files(folder, name):
    path = folder/(name+".i32")
    with path.open("rb") as file:
        assert file_digest(file, "sha256").hexdigest() == INPUT_DIGESTS[name]
    clauses = np.memmap(path, dtype="<i4", mode="r").reshape(-1, 3)
    decorated = name.endswith("decorated")
    row_count = 25 if decorated else 19
    step = 4 if decorated else 3
    stride = 3*step+1
    count, remainder = divmod(len(clauses), row_count)
    assert not remainder and count % 30 == 0
    max_name = max(int(clauses.max()), -int(clauses.min()))
    anchor = max_name-stride*count
    raw = np.zeros((count, 3), dtype=np.int32)
    seen = np.zeros(max_name+1, dtype=bool)
    sections = ["cyclic-0", "cyclic-1"]
    if name.startswith("opposite"):
        sections += ["prior-0", "prior-1"]
    words = {}
    for tag in sections:
        bitfile = folder/(name+"-"+tag+".u8")
        word = np.memmap(bitfile, dtype=np.uint8, mode="r")
        assert len(word) == max_name+1 and word[0] == 0 and word.max() <= 1
        words[tag] = word
    failures = {tag: [] for tag in words}
    for start in range(0, len(clauses), 65536):
        chunk = clauses[start:start+65536]
        sites = np.abs(chunk)
        assert np.all(sites) and np.all(sites[:, 0] != sites[:, 1])
        assert np.all(sites[:, 0] != sites[:, 2]) and np.all(sites[:, 1] != sites[:, 2])
        seen[sites] = True
        top = sites.max(axis=1)
        blocks, offset = np.divmod(top-anchor-1, stride)
        assert np.all((blocks >= 0) & (blocks < count))
        selected = (offset < 3*step) & (offset % step == 2)
        block, port = blocks[selected], offset[selected]//step
        # Recover the original literal from the numbered one-use helper of each three-literal row.
        cut, highest = chunk[selected], top[selected]
        assert np.all(np.any(cut == highest[:, None], axis=1))
        assert np.all(np.any(cut == (highest-1)[:, None], axis=1))
        assert len(np.unique(3*block+port)) == len(block) and not np.any(raw[block, port])
        literal = cut.sum(axis=1)-highest-(highest-1)
        assert np.all((np.abs(literal) < anchor) & (literal != 0))
        raw[block, port] = literal
        for tag, word in words.items():
            failed = np.flatnonzero(np.all(word[sites] == (chunk < 0), axis=1))
            failures[tag].extend((start+int(i), int(blocks[i])) for i in failed)
    assert np.all(raw) and seen[1:].all() and not seen[0]
    # Check the actual two reported orientations on the signed exterior sites.
    exterior = np.unique(np.abs(raw[:, 1:]))
    for tag in sections[::2]:
        other = tag[:-1]+"1"
        assert np.all(words[tag][exterior] ^ words[other][exterior])
    for tag, word in words.items():
        old_failed = np.flatnonzero(np.all(word[np.abs(raw)] == (raw < 0), axis=1))
        assert sorted(i for _, i in failures[tag]) == old_failed.tolist()
        assert len(old_failed) == int(tag.startswith("prior") or name.startswith("adjacent"))
    stars = raw.reshape(-1, 30, 3)
    pivots = stars[:, 0, 0]
    assert np.all(pivots > 0) and len(np.unique(pivots)) == len(stars)
    assert np.all(stars[:, :15, 0] == pivots[:, None]) and np.all(stars[:, 15:, 0] == -pivots[:, None])
    supports = np.sort(np.abs(stars[:, :, 1:]).reshape(-1, 60), axis=1)
    assert np.all(supports[:, 1:] != supports[:, :-1])
    distinct, sequence = np.unique(supports, axis=0, return_inverse=True)
    divisor, minimum = marker_divisor(distinct, sequence.tolist())
    lengths = [d for d in range(1, len(stars)+1) if len(stars) % d == 0]
    accepted = [d for d in lengths if divisor % d == 0]
    assert minimum >= 2 and 1 in accepted and any(d not in accepted for d in lengths)
    return (len(clauses), max_name, len(stars), len(distinct), minimum, accepted,
            len(lengths)-len(accepted), failures)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", nargs="?", type=Path,
                        help="use the original signed input and dense returned-word files from the parent emitter")
    args = parser.parse_args()
    print("one-private-marker exhaustive unsigned comparisons", marker_controls(), flush=True)
    with TemporaryDirectory() as temporary:
        folder = args.folder or Path(temporary)
        if args.folder is None:
            from check_native_words_through_essential_six_cycle_sat_conflicts import file_words
            for opposed in (False, True):
                file_words(opposed, folder, True)
        for name in INPUT_DIGESTS:
            print("independent literal word and unsigned-block audit", name, audit_files(folder, name), flush=True)
