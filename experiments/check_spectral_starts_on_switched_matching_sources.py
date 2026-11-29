"""Exact sign certificates, printed losses, strict trajectories and both physical printers."""

from collections import Counter
from fractions import Fraction
from math import isqrt
from random import Random

import numpy as np

from check_parity_scores_at_five_row_junctions import realize_source_word
from check_signed_literal_votes_on_matching_error_sources import literal_loss, match_all_types
from signed_literal_votes_on_matching_error_sources import (
    balanced_layer_corner, linear_type_fixture, switched_corners,
)
from spectral_starts_on_switched_matching_sources import SignedPairStart


def unit_sign_certificate(model):
    matrix = model.blocks.sum(axis=0)
    values, vectors = np.linalg.eigh(matrix.astype(float))
    size = len(values)
    q, h = 1 << 30, 1 << 20
    integers = np.rint(q * vectors).astype(np.int64)
    levels = np.rint(h * values).astype(np.int64)
    bound = int(abs(matrix).sum(axis=1).max())
    # Exact int64 arithmetic below. Cauchy also bounds every partial dot product.
    assert max(sum(int(v)**2 for v in column) for column in integers.T) < 2**61
    assert int(abs(integers).max()) * (bound*h + int(abs(levels).max())) < 2**62
    gram = integers.T @ integers - q*q*np.eye(size, dtype=np.int64)
    error = (matrix @ integers)*h - integers*levels
    delta = Fraction(size * int(abs(gram).max()), q*q)
    residual = Fraction(size * int(abs(error).max()), q*h)
    assert delta < 1
    deviation = residual + delta * (bound + Fraction(int(abs(levels).max()), h))
    reports = []
    for j, neighbor in ((0, 1), (-1, -2)):
        gap = Fraction(abs(int(levels[j]) - int(levels[neighbor])), h)
        assert 2*deviation < gap
        column_error = Fraction((1 + isqrt(size)) * int(abs(error[:, j]).max()), q*h)
        sign_margin = Fraction(int(abs(integers[:, j]).min()), q)
        assert column_error < sign_margin * (gap - deviation)
        words = tuple(model.starts(integers[:, j]))
        losses = tuple(literal_loss(model.repair.rows, word) for word in words)
        reports.append((min(losses), words[losses.index(min(losses))]))
    return reports


def fixture():
    typed = list(linear_type_fixture(67, 33, 31))
    masks, placed = [], Counter()
    for _, typ, _ in typed:
        masks.append(balanced_layer_corner(typ.bit_count() % 2, placed[typ] // 67))
        placed[typ] += 1
    marks = match_all_types(typed, 67)
    rng = Random(992571)
    switch = rng.getrandbits(402)
    for relative in (None, masks):
        yield switched_corners(typed, marks, switch, rng, relative_masks=relative)


def check_family():
    summaries = []
    native = seeds = checked_edges = 0
    for rows, expected in zip(fixture(), ((17, 17), (745, 748))):
        model = SignedPairStart(rows, Random(11))
        repair = model.repair
        assert len(rows) == 17152 and 3*len(rows)//32 == 1608
        cert = unit_sign_certificate(model)
        assert tuple(loss for loss, _ in cert) == expected
        for decorated in (False, True):
            native += realize_source_word(rows, min(cert)[1], decorated)
        # A raw switch, row reversal and literal reordering preserve each vote-frame matrix.
        gauge = Random(874).getrandbits(402)
        switched = [tuple(-lit if gauge >> (abs(lit)-1) & 1 else lit
                          for lit in reversed(row)) for row in reversed(rows)]
        fresh = SignedPairStart(switched, Random(11))
        assert fresh.vote == model.vote ^ gauge
        assert np.array_equal(model.blocks, fresh.blocks)
        measured = {}
        raw_passes = repaired_passes = 0
        for corner in (None, *range(8)):
            for centered in (False, True):
                for _, direction in model.directions(corner, centered):
                    for raw in model.starts(direction):
                        seeds += 1
                        # A trajectory and all its even-shore translates have the same
                        # syndrome and the same four loss scores up to permutation.
                        word = min(raw ^ shift for shift in repair.shifts)
                        if word not in measured:
                            initial = min(repair.ordinary_loss(word ^ g) for g in repair.shifts)
                            best = initial
                            last_count = None
                            for current, count, scores in repair.visits(Random(43), word):
                                if last_count is not None:
                                    assert count < last_count
                                    checked_edges += 1
                                last_count = count
                                best = min(best, min(scores))
                                if 32*best < 3*len(rows):
                                    index = scores.index(min(scores))
                                    assert literal_loss(rows, current ^ repair.shifts[index]) == min(scores)
                                    break
                            measured[word] = initial, best
                        initial, best = measured[word]
                        raw_passes += 32*initial < 3*len(rows)
                        repaired_passes += 32*best < 3*len(rows)
        summaries.append((expected, raw_passes, repaired_passes))
    return summaries, seeds, checked_edges, native


if __name__ == "__main__":
    print("unit-weight certified losses, initial/trajectory passages, orientations, flips, native rows",
          *check_family(), flush=True)
