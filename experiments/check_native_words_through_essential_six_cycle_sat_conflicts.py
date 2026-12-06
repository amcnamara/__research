"""Read the two numbered printers with a physically necessary six-cycle in the decoded SAT formula."""

import argparse
from collections import Counter
from hashlib import file_digest
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import numpy as np

from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_physical_sat_matches_against_two_old_center_rules import preserve_selector_names
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from essential_cycle_terms_on_punctured_physical_sat_sources import cyclic_requests
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from physical_words_from_logarithmic_sat_matching_deficiency import (
    ConflictTreeSource, conflict_triangle_words, cyclic_triangle_words,
)

FILE_HASHES = {
    "opposite-bare": "85d74f4f682fc9a5059de292650fe122f70ad657e8fe55d2589c46b64196bb4a",
    "opposite-decorated": "da0e2edcdb64aeb01b449a10cf838b1318cde864ad1dbb1a1265ff8ed4d0f8e3",
    "adjacent-bare": "8c0697a0ba9a7373c123cbd329e210da49c9ade46561c457046b657da88ee479",
    "adjacent-decorated": "922a4e506dc4ee5d0d8562f0953f192e41cabc9f9b64f4ab7a118dfdcf2b3c30",
}


def raw_fixture(bad):
    rr, _ = cyclic_requests(1, 15, incompatible=bad)
    old = regularize_pair_requests(rr).rows
    names = sorted({abs(lit) for row in old for lit in row})
    index = {name: i for i, name in enumerate(names, 1)}
    signed = Counter(tuple(sorted((index[abs(lit)] * (1 if lit > 0 else -1) for lit in row), key=abs)) for row in old)
    frames = preserve_selector_names(old, 13763)
    raw = ordinary_rows(tuple(enumerate(frames)))
    rng = Random(17171)
    flipped = {v for v in sorted({abs(lit) for _, a, b in raw for lit in (a, b)}) if rng.randrange(2)}
    raw = [(p, -a if abs(a) in flipped else a, -b if abs(b) in flipped else b) for p, a, b in raw]
    return raw, signed, rng


def native_words(bad):
    raw, signed, rng = raw_fixture(bad)
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [row[::-1] for block in blocks for row in block]
        del blocks
        rng.shuffle(printed)
        for reader in ((cyclic_triangle_words,) if bad else (cyclic_triangle_words, conflict_triangle_words)):
            result = reader(printed)
            assert result is not None and result.clauses == signed and result.length == 1
            scores = tuple(literal_score(printed, word) for word in result.words)
            assert scores == result.costs == (result.old_loss, result.old_loss)
            assert (min(scores) == 0) == (reader == cyclic_triangle_words and not bad)
            print("incompatible, literal clauses, reader, complete old and physical losses:",
                  bad, len(printed), reader.__name__, result.old_loss, scores, flush=True)
            del result
        del printed


def file_words(bad, folder, save):
    raw, expected, _ = raw_fixture(bad)
    for decorated in (False, True):
        name = ("adjacent" if bad else "opposite") + ("-decorated" if decorated else "-bare")
        filename = folder/(name+".i32")
        digest = write_native(filename, raw, decorated)
        assert digest == FILE_HASHES[name]
        parsed = PackedNative(filename)
        assert parsed.raw.rows == tuple(raw) and parsed.decorated == decorated
        print("file, received clauses and full input SHA256:", name, len(parsed.rows), digest, flush=True)
        for cyclic in ((True,) if bad else (True, False)):
            result = parsed.triangle_words(lambda rows: ConflictTreeSource(rows).conflict_word(allow_residual=cyclic),
                                           ConflictTreeSource)
            assert result is not None and result.clauses == expected and result.length == 1
            price = int(bad or not cyclic)
            assert result.costs == (price, price) and result.old_loss == price
            print("file, cyclic reader and both checked complete-word costs:", name, cyclic, result.costs, flush=True)
            if save:
                for flip, word in enumerate(result.words):
                    # All names in this test are consecutive. Offset zero is an extra leading zero byte.
                    assert np.array_equal(word.source_names, np.arange(1, word.anchor))
                    suffix = ("cyclic" if cyclic else "prior") + "-" + str(flip)
                    path = folder/(name+"-"+suffix+".u8")
                    with path.open("wb") as out:
                        out.write(bytes(1))
                        word.source_bits.tofile(out)
                        out.write(bytes(1))
                        word.private_bits.tofile(out)
                    with path.open("rb") as out:
                        print("named bit file and SHA256:", path.name, file_digest(out, "sha256").hexdigest(), flush=True)
        del parsed
        if not save:
            filename.unlink()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", nargs="?", default="both", choices=("both", "compatible", "incompatible"))
    parser.add_argument("--tuples", action="store_true", help="use the original in-memory public entry")
    parser.add_argument("--output", type=Path, help="retain literal int32 inputs and dense uint8 named words")
    args = parser.parse_args()
    with TemporaryDirectory() as temporary:
        folder = args.output or Path(temporary)
        folder.mkdir(exist_ok=True)
        for incompatible in (False, True):
            if args.mode == "both" or (args.mode == "incompatible") == incompatible:
                if args.tuples:
                    native_words(incompatible)
                else:
                    file_words(incompatible, folder, args.output is not None)
