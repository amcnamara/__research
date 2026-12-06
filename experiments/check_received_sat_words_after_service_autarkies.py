"""Read the original signed numbered clauses, construct each word and rescore every bit."""

from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from check_numbered_words_at_two_underpriced_sat_roots import audit_named_word, expected_clauses
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_physical_sat_matches_against_two_old_center_rules import preserve_selector_names
from check_words_at_growing_physical_sat_matching_deficiency import signed_source
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from indexed_sat_prices_on_two_variable_separators import two_separator_center
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from physical_sat_words_from_maximum_service_autarkies import (
    maximum_service_assignment, service_autarky_old_word,
)
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from positive_prices_at_six_use_sat_conflict_roots import price_chart, repair_old
from three_connected_tiles_for_physical_sat_autarkies import competing_modes, modal_requests


def bare_mode(counts):
    source = ConflictTreeSource(counts)
    chart = price_chart(source)
    return repair_old(source, chart, maximum_service_assignment(chart))[0]


def replay(folder, requests, expected_losses, expected_native):
    old = signed_source(requests, 26190)
    expected = expected_clauses(old)
    raw = ordinary_rows(tuple(enumerate(preserve_selector_names(old, 26401))))
    rng = Random(26403)
    switches = {v for v in sorted({abs(lit) for _, a, b in raw for lit in (a, b)}) if rng.randrange(2)}
    for i, (p, a, b) in enumerate(raw):
        raw[i] = (p, -a if abs(a) in switches else a, -b if abs(b) in switches else b)
    for decorated in (False, True):
        path = folder/("decorated" if decorated else "bare")
        digest = write_native(path, raw, decorated)
        data = PackedNative(path)
        fits = data.compare_triangle_words((
            service_autarky_old_word, bare_mode, lambda c: two_separator_center(c.elements()),
            lambda c: ConflictTreeSource(c).conflict_word(allow_residual=True)), ConflictTreeSource)
        assert all(f and f.length == 1 and f.clauses == expected for f in fits)
        assert tuple(f.old_loss for f in fits) == expected_losses
        assert tuple(f.costs for f in fits) == tuple((loss, loss) for loss in expected_native)
        print("raw inputs, format, received ordinary cells, clauses and SHA256", len(old), decorated,
              len(data.raw.stars), len(data.rows), digest, flush=True)
        for label, fit in zip(("autarky", "initial mode", "two-site", "old SAT"), fits, strict=True):
            hashes = []
            for word, loss in zip(fit.words, fit.costs, strict=True):
                failed, word_hash = audit_named_word(word, data.rows)
                assert len(failed) == loss
                hashes.append(word_hash)
            print(label, fit.old_loss, fit.costs, hashes, flush=True)
        assert fits[0].costs == (0, 0)
        assert min(fits[1].costs) > 0 and min(fits[2].costs) > 0
        assert fits[3].costs == (expected_losses[3],)*2
        del fits, data


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        replay(Path(folder), competing_modes(4), (0, 2, 38, 0), (0, 2, 38, 0))
        replay(Path(folder), modal_requests(3), (0, 1, 238, 1), (0, 1, 236, 1))
