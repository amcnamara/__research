"""Recover the paid pair-separator and earlier words from each full signed ternary file."""

from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from check_numbered_words_at_two_underpriced_sat_roots import audit_named_word, expected_clauses
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_physical_sat_matches_against_two_old_center_rules import preserve_selector_names
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from indexed_sat_prices_on_two_variable_separators import two_separator_old_word
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from sat_words_from_articulation_prices_at_physical_conflict_roots import articulation_center
from signed_two_port_chains_of_five_neighbor_sat_cells import signed_chain


def replay(folder, terminal, *, join_leaves=False, live_ports=False):
    old = signed_chain(16, terminal=terminal, join_leaves=join_leaves, live_ports=live_ports)
    expected = expected_clauses(old)
    frames = preserve_selector_names(old, 26507)
    raw = ordinary_rows(tuple(enumerate(frames)))
    del frames
    rng = Random(26509)
    flipped = {v for v in sorted({abs(v) for _, a, b in raw for v in (a, b)}) if rng.randrange(2)}
    for i, (p, a, b) in enumerate(raw):
        raw[i] = (p, -a if abs(a) in flipped else a, -b if abs(b) in flipped else b)
    for decorated in (False, True):
        path = folder/("decorated" if decorated else "bare")
        digest = write_native(path, raw, decorated)
        data = PackedNative(path)
        ps = []
        methods = (lambda c: two_separator_old_word(c, prices=ps), lambda c: articulation_center(c.elements()),
                   lambda c: ConflictTreeSource(c).conflict_word(allow_residual=True))
        fits = data.compare_triangle_words(methods, ConflictTreeSource)
        assert all(fit and fit.clauses == expected and fit.length == 1 for fit in fits)
        assert fits[0].old_loss == 0 and fits[0].costs == (0, 0)
        assert fits[1].old_loss == (235 if live_ports else 33 if terminal is None else 250)
        if live_ports:
            assert fits[1].costs == (233, 233)
            assert digest == ("a600a0f8e2d83f9231a7f4a317c7134d901ba7b01e7b30d7e180936777eb772e" if decorated else
                              "424879d7288fc961df9f1d5be3cfb1258a43c7c7ba39016f0c8b5c5e5b9b355e")
        else:
            old_native = 33 if terminal is None else (249 if join_leaves else 244)
            assert fits[1].costs == (old_native, old_native)
        assert fits[2].old_loss == int(terminal is not None)
        assert fits[2].costs == (fits[2].old_loss,)*2
        print("terminal, joined, shared ports, layout, old clauses, native clauses, input SHA256",
              terminal, join_leaves, live_ports, decorated, len(expected), len(data.rows), digest, flush=True)
        for label, fit in zip(("two sites", "one site", "SAT fallback"), fits, strict=True):
            hashes = []
            for word, loss in zip(fit.words, fit.costs, strict=True):
                failed, word_digest = audit_named_word(word, data.rows)
                assert len(failed) == loss
                hashes.append(word_digest)
            print(label, fit.old_loss, fit.costs, hashes, flush=True)
        mixed = [p for p in ps if len(p.values) == 4 and p.values[0]+p.values[3] != p.values[1]+p.values[2]]
        assert bool(mixed) == (terminal is not None)
        if live_ports:
            assert (len(ps), max(max(p.deficits) for p in ps), sum(p.copies for p in ps), len(mixed)) == (89, 3, 91, 67)
        elif join_leaves:
            assert (len(ps), max(max(p.deficits) for p in ps), sum(p.copies for p in ps), len(mixed)) == (96, 3, 92, 70)
            assert digest == ("5c5595d847407a577e8fbadaec6993622bcce2c57531f104e28c494ed6172449" if decorated else
                              "3ef891c5d223ab2e61df09e262abe060a561c3c2dc1a179858339a4422d83408")
        print("bags, maximum measured deficiency, outgoing copies, nonseparable messages",
              len(ps), max(max(p.deficits) for p in ps), sum(p.copies for p in ps), len(mixed), flush=True)
        del data, fits


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        for terminal in (None, (1, 3)):
            replay(Path(folder), terminal)
        replay(Path(folder), (1, 3), join_leaves=True)
        replay(Path(folder), (1, 3), join_leaves=True, live_ports=True)
