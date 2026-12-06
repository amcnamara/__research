"""Score shared-variable and global-deficit choices on the very same received clauses."""

import argparse
from collections import Counter
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from check_numbered_words_at_two_underpriced_sat_roots import audit_named_word, expected_clauses
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_physical_sat_matches_against_two_old_center_rules import preserve_selector_names
from connected_articulation_gates_on_five_neighbor_sat_cells import articulation_requests
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from positive_prices_at_six_use_sat_conflict_roots import priced_center
from sat_words_from_articulation_prices_at_physical_conflict_roots import articulation_old_word


FILES = {"bare": "0667202facdb005ce15f9f56cc4446a9c8e142ad94253c43358a24c551abcff7",
         "decorated": "5dd23812cd6244e654d5135de77a253d2deb2d4addfebce415e8d04899e386ce"}


def check(folder, *, replay_only=False):
    requests, _ = articulation_requests(1, 12)
    old = regularize_pair_requests(requests).rows
    expected = expected_clauses(old)
    if not replay_only:
        frames = preserve_selector_names(old, 24051)
        raw = ordinary_rows(tuple(enumerate(frames)))
        del frames
        rng = Random(24053)
        flipped = {v for v in sorted({abs(v) for _, a, b in raw for v in (a, b)}) if rng.randrange(2)}
        for i, (p, a, b) in enumerate(raw):
            raw[i] = (p, -a if abs(a) in flipped else a, -b if abs(b) in flipped else b)
        for decorated, name in ((False, "bare"), (True, "decorated")):
            digest = write_native(folder/(name+".i32"), raw, decorated)
            assert digest == FILES[name]
            print(name, "signed file SHA256", digest, flush=True)
        del raw
    for decorated, name in ((False, "bare"), (True, "decorated")):
        data = PackedNative(folder/(name+".i32"))
        assert data.decorated == decorated
        prices = []

        def chart_word(counts):
            return articulation_old_word(counts, prices=prices)

        methods = (chart_word, lambda c: ConflictTreeSource(c).conflict_word(allow_residual=True),
                   lambda c: priced_center(c.elements()))
        results = data.compare_triangle_words(methods, ConflictTreeSource)
        for title, result in zip(("articulation", "SAT fallback", "global price fallback"), results, strict=True):
            assert result and result.length == 1 and result.clauses == expected
            print(name, len(data.rows), len(result.clauses), title, result.old_loss, result.costs, flush=True)
            for word, native_loss in zip(result.words, result.costs, strict=True):
                failed, digest = audit_named_word(word, data.rows)
                assert len(failed) == native_loss
                print("named word SHA256 and failed literal rows", digest, len(failed), failed[:5], flush=True)
        assert (results[0].old_loss, results[0].costs) == (0, (0, 0))
        assert (results[1].old_loss, results[1].costs) == (2, (2, 2))
        assert (results[2].old_loss, results[2].costs) == (684, (674, 674))
        assert len(prices) == 200 and max(v.deficit for v in prices) == 2
        assert sum(v.unary_copies for v in prices) == 22
        print("unary copies per actual pinned service", dict(sorted(Counter(v.unary_copies for v in prices).items())),
              flush=True)
        del data, results


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--replay-only", action="store_true")
    args = parser.parse_args()
    if args.replay_only and args.directory is None:
        parser.error("--replay-only requires --directory")
    with TemporaryDirectory() as tmp:
        folder = args.directory or Path(tmp)
        folder.mkdir(exist_ok=True)
        check(folder, replay_only=args.replay_only)
