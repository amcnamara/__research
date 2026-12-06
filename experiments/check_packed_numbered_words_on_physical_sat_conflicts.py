"""Reprint, invert and audit signed native clause files, including corrupt and sparse-name controls."""

from hashlib import file_digest
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def write_native(filename, raw, decorated):
    """Write all literal rows in an invertible global permutation with permuted literal positions."""
    old = np.asarray(raw, dtype=np.int64)
    anchor = int(np.abs(old).max())+1
    _, _, (template,) = print_native([(1, 2, 3)], decorated)
    stride = 13 if decorated else 10
    if anchor+stride*len(old) > 2**31-1:
        raise ValueError("physical names exceed the signed int32 file format")
    size = len(old)*len(template)
    multiplier = 257
    while gcd(multiplier, size) != 1:
        multiplier += 1
    data = np.memmap(filename, dtype="<i4", mode="w+", shape=(size, 3))
    for start in range(0, len(old), 2048):
        source = old[start:start+2048]
        base = anchor + stride*np.arange(start, start+len(source))
        block = np.empty((len(source), len(template), 3), dtype=np.int32)
        for j, row in enumerate(template):
            for lane, lit in enumerate(row[::-1]):
                name = abs(lit)
                if name <= 3:
                    column = source[:, name-1]
                elif name == 4:
                    column = anchor
                else:
                    column = base+name-4
                block[:, j, lane] = column if lit > 0 else -column
        serial = np.arange(start*len(template), (start+len(source))*len(template))
        data[(multiplier*serial+41)%size] = block.reshape(-1, 3)
    data.flush()
    del data
    with open(filename, "rb") as file:
        return file_digest(file, "sha256").hexdigest()


def raw_controls():
    sites = [i if i < 50 else i+73 for i in range(1, 63)]
    first = max(sites)+1
    raw = []
    for j in range(4):
        chosen = sites[j%3:j%3+60]
        for i, (a, b) in enumerate(zip(chosen[::2], chosen[1::2], strict=True)):
            pivot = first+j
            raw.append((pivot if i < 15 else -pivot, -a if i%3 else a, -b if j%2 else b))
    return raw


def small_controls(folder):
    raw = raw_controls()
    counts = [0, 0, 0]
    for decorated in (False, True):
        filename = folder/"native"
        write_native(filename, raw, decorated)
        parsed = PackedNative(filename)
        assert parsed.decorated == decorated and parsed.raw.rows == tuple(raw)
        anchor, last, blocks = print_native(raw, decorated)
        received = [tuple(map(int, row)) for row in parsed.rows]
        assert sorted(tuple(sorted(row)) for row in received) == sorted(
            tuple(sorted(row)) for block in blocks for row in block)
        stars = {abs(group[0][0]): group for group in (raw[i:i+30] for i in range(0, len(raw), 30))}
        names = {abs(v) for row in received for v in row}
        mapping = {v: v for v in names}
        external = sorted({abs(v) for _, a, b in raw for v in (a, b)})
        for seed in range(5):
            exterior = {v: int((v*31+seed*7)%17 < 8) for v in external}
            for flip in (0, 1):
                word, cost = parsed.word(exterior, flip)
                reference, paid = complete_literal_word(received, raw, decorated, mapping, stars,
                                                        {v: bit ^ flip for v, bit in exterior.items()})
                assert paid == cost == literal_score(received, word)
                assert all(reference[v] == word[v] for v in names)
                assert word[anchor] == word[last] == 0
                counts[0] += len(names)
                counts[1] += len(received)
        # A duplicate can replace a well-formed row, and a source sign can disagree at a helper.
        corrupt = np.array(parsed.rows)
        del parsed
        for mode in range(4):
            changed = corrupt.copy()
            if mode == 0:
                changed[0] = changed[1]
            elif mode == 1:
                i, j = np.argwhere(np.abs(changed) < anchor)[0]
                changed[i, j] *= -1
            elif mode == 2:
                i, j = np.argwhere(np.abs(changed) > anchor)[0]
                changed[i, j] = anchor
            else:
                changed[0, 0] = 0
            changed.tofile(filename)
            try:
                PackedNative(filename)
            except ValueError:
                counts[2] += 1
            else:
                raise AssertionError("accepted a damaged numbered print")
    print("named bits, literal scores and rejected corrupted files:", *counts, flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        small_controls(Path(folder))
