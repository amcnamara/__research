"""Recover both positive-loss SAT words on the same globally permuted bare and decorated files."""

import argparse
from collections import Counter
from functools import partial
from hashlib import sha256
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import numpy as np

from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_physical_sat_matches_against_two_old_center_rules import preserve_selector_names
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from positive_prices_at_six_use_sat_conflict_roots import optimized_old_word
from punctured_sat_gates_at_two_underpriced_conflict_roots import gated_roots


FILES = {"bare": "9413aa5d72256a7c850f606b66d3a37c71e8197115b6e88638d31a58ec697277",
         "decorated": "afa3f8247beaf65304a9f854057a752ac68b2619a5679a2e06a4c3bcfc991b57"}


def expected_clauses(rows):
    names = sorted({abs(lit) for row in rows for lit in row})
    spell = {name: j for j, name in enumerate(names, 1)}
    return Counter(tuple(sorted((spell[abs(lit)]*(1 if lit > 0 else -1) for lit in row), key=abs))
                   for row in rows)


def make_files(folder, old):
    frames = preserve_selector_names(old, 19409)
    raw = ordinary_rows(tuple(enumerate(frames)))
    del frames
    rng = Random(19411)
    flipped = {v for v in sorted({abs(v) for _, a, b in raw for v in (a, b)}) if rng.randrange(2)}
    for i, (p, a, b) in enumerate(raw):
        raw[i] = (p, -a if abs(a) in flipped else a, -b if abs(b) in flipped else b)
    for decorated, name in ((False, "bare"), (True, "decorated")):
        digest = write_native(folder/(name+".i32"), raw, decorated)
        assert digest == FILES[name]
        print("numbered layout, clauses and full SHA256:", name, (25 if decorated else 19)*len(raw),
              digest, flush=True)


def audit_named_word(word, rows):
    # Address zero and the common anchor both have the stipulated value zero.
    bits = np.zeros(word.anchor+1+word.private_bits.size, dtype=np.uint8)
    bits[word.source_names] = word.source_bits
    bits[word.anchor+1:] = word.private_bits.ravel()
    failed = []
    for start in range(0, len(rows), 65536):
        block = rows[start:start+65536]
        mask = (bits[np.abs(block)] == (block < 0)).all(axis=1)
        failed.extend(int(i)+start for i in np.flatnonzero(mask))
    return failed, sha256(bits).hexdigest()


def replay(folder, old):
    expected = expected_clauses(old)
    for decorated, name in ((False, "bare"), (True, "decorated")):
        parsed = PackedNative(folder/(name+".i32"))
        assert parsed.decorated == decorated
        choices = (optimized_old_word, partial(optimized_old_word, prior=True),
                   lambda c: ConflictTreeSource(c).conflict_word(allow_residual=True))
        results = parsed.compare_triangle_words(choices, ConflictTreeSource)
        for (method, cost), result in zip((("priced", 3), ("unit", 4), ("SAT fallback", 4)), results, strict=True):
            assert result and result.length == 1 and result.clauses == expected
            assert result.old_loss == cost and result.costs == (cost, cost)
            print("layout, literal clauses, chosen length, recovered signed clauses, method, old and full losses:",
                  name, len(parsed.rows), result.length, len(result.clauses), method, result.old_loss,
                  result.costs, flush=True)
            for word in result.words:
                failures, digest = audit_named_word(word, parsed.rows)
                assert len(failures) == cost
                print("actual failed native row positions and named word SHA256:", failures, digest, flush=True)
            del result
        del results, parsed


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--directory", type=Path, help="keep both generated int32 inputs in this directory")
    parser.add_argument("--replay-only", action="store_true", help="read the two existing files")
    args = parser.parse_args()
    if args.replay_only and args.directory is None:
        parser.error("--replay-only requires --directory")
    with TemporaryDirectory() as transient:
        folder = args.directory or Path(transient)
        folder.mkdir(exist_ok=True)
        requests, _ = gated_roots()
        old = regularize_pair_requests(requests).rows
        if not args.replay_only:
            make_files(folder, old)
        replay(folder, old)
