"""Check the affine fork quotient, the connected ring family, and two independent native reads."""

from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import sys

from affine_tables_after_signed_fork_cycles import affine_fork_assignment, affine_fork_numbered_pair, affine_fork_word
from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from binary_fork_projection_on_numbered_sat import ForkFormula, fork_formula
from check_binary_low_services_on_signed_sat_covers import literal_loss
from check_duplicate_fork_requests_on_numbered_sat import signed_print
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW, file_digest, native_score
from check_weighted_majority_on_one_joined_signed_sat_print import diagnostic_frames
from direct_native_costs_on_pooled_numbered_sat_stars import ordered_star_signature
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import fitted_requests, numbered_request_pair
from independent_separating_parities_for_two_scope_sat import two_scope_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from parity_frames_on_two_link_sat_sources import transported_parity_word
from reading_signed_sat_multiplicities_with_two_calibrated_banks import numbered_occurrence_comparisons
from separating_mixed_services_on_numbered_sat import numbered_service_pair
from signed_parity_rings_with_ternary_fork_requests import attaining_ring_counts, guarded_parity_rings
from transporting_old_sat_words_to_safe_matching_frames import FrameTransport


def centers(counts, fit=affine_fork_word, label="affine forks"):
    system = FrameTransport(counts)
    safe = system.source.fit()
    requests = fitted_requests(counts)
    selected = requests.word if requests.loss <= safe.failed else safe.word
    return {"safe slots": safe.word, "request matching": selected,
            "transported requests": system.from_word(selected).default_word,
            "transported parity": system.from_word(two_scope_word(counts).word).default_word,
            label: fit(counts)}


def emit(folder, seed=10, repeats=12):
    encoding = guarded_parity_rings(3, [(0, 1, 2)], [1])
    emit_comparison(folder, encoding, centers, "affine forks", "fork-cycle", seed, repeats)


def comparison_frames(encoding, read_centers, perfect_label, seed, repeats, donor_label):
    """Select a shared false donation in the received marker frame and build the calibrated stars."""
    rows = list(encoding.rows)
    Random(seed).shuffle(rows)
    old = {}

    def choose(frames, occurrences):
        coordinates = {abs(v): (abs(v), 0) for frame in frames for v in frame}
        reversal = {}
        for i, frame in enumerate(frames[::2], 1):
            star = [(i if j < 15 else -i, a, b)
                    for j, (a, b) in enumerate(zip(frame[::2], frame[1::2], strict=True))]
            banks = ordered_star_signature(star, coordinates)
            reversal[i] = banks[::-1] < banks
        counts = Counter({tuple(-v if reversal[abs(v)] else v for v in row): len(reps)
                          for row, reps in occurrences.items()})
        for label, word in read_centers(counts).items():
            old[label] = {v: bit ^ reversal[v] for v, bit in word.items()}
        return old[donor_label]

    def select(occurrences, center):
        failed = {label: {row for row in occurrences if all(word[abs(v)] == (v < 0) for v in row)}
                  for label, word in old.items() if label != perfect_label}
        common = set.intersection(*failed.values())
        clean = set(occurrences) - set.union(*failed.values())
        for first in sorted(common):
            owner = min(map(abs, first))
            opposite = -next(v for v in first if abs(v) == owner)
            for second in sorted(clean):
                if opposite in second:
                    print("Donors and old comparator losses", first, second,
                          {label: len(bad) for label, bad in failed.items()}, flush=True)
                    return first, second
        raise ValueError("the marker presentation lacks a shared failed donor")

    return diagnostic_frames(False, marker_rows=rows, choose_center=choose,
                             select_rows=select, scoring_repeats=repeats)


def emit_comparison(folder, encoding, read_centers, perfect_label, prefix, seed, repeats,
                    *, donor_label="transported parity"):
    """Select a shared false donation and serialize the two complete calibrated inputs."""
    frames, measures = comparison_frames(encoding, read_centers, perfect_label, seed, repeats, donor_label)
    ordinary = ordinary_rows(tuple(enumerate(frames)))
    for decorated in (False, True):
        printed = signed_print(ordinary, decorated)
        path = folder / (prefix + ("-decorated.rows" if decorated else "-bare.rows"))
        with path.open("wb") as stream:
            for row in printed:
                stream.write(ROW.pack(*row))
        print("Emitted", path.name, measures, len(frames), len(printed), file_digest(path), flush=True)


def receive(path):
    printed = tuple(ROW.iter_unpack(path.read_bytes()))
    names = {abs(v) for row in printed for v in row}
    digest = file_digest(path)
    sizes = {"df62ef3ec4aeda7cc6595a5b032ecce1e4cbc11086b4c006596f92fc7edc11a7": (645240, 350761),
             "fd28ed94fcf20490d70c8f2059c9341cdc0802a296e40f9f8f724bb00769dd9f": (849000, 452641)}
    assert sizes[digest] == (len(printed), len(names))
    source, _ = record_from_native(printed)
    cutoff = Fraction(45*len(source.stars), 16)
    best = {}
    cache = {}
    def fit(counts, label):
        key = tuple(sorted(counts.items()))
        if key not in cache:
            cache[key] = centers(counts)
        return cache[key][label]
    labels = ("safe slots", "request matching", "transported requests", "transported parity", "affine forks")
    additional = {label: (lambda counts, label=label: fit(counts, label)) for label in labels}
    hypotheses = []
    for chart in numbered_occurrence_comparisons(printed, additional_centers=additional):
        hypotheses.append(chart.length)
        for label, pairs in chart.readouts.items():
            costs = tuple(native_score(printed, names, word) for word, _ in pairs)
            assert costs == tuple(cost for _, cost in pairs)
            if label not in best or (max(costs), sum(costs)) < (max(best[label]), sum(best[label])):
                best[label] = costs
    result = affine_fork_numbered_pair(printed, 4)
    assert tuple(native_score(printed, names, word) for word in result.words) == result.costs == (0, 0)
    assert best["affine forks"] == (0, 0)
    assert set(hypotheses) == {None, 1} and cutoff == Fraction(12735, 4)
    assert [best[label] for label in labels[:-1]] == [(4180, 4180), (4177, 4177),
                                                      (4177, 4177), (4178, 4178)]
    print("Received", path.name, digest, len(printed), len(names), cutoff, hypotheses,
          result.method, best, flush=True)
    assert all(min(best[label]) >= cutoff for label in labels[:-1])
    for label, read, expected in (
        ("general requests", lambda: numbered_request_pair(printed, 4), (6422, 6422)),
        ("general parity", lambda: numbered_service_pair(printed, 4, transported_parity_word), (6422, 6422)),
        ("bank", lambda: numbered_bank_pair(printed), (58, 58)),
    ):
        previous = read()
        assert tuple(native_score(printed, names, word) for word in previous.words) == previous.costs == expected
        print("Previously available reader", label, previous.costs, flush=True)


def old_family():
    for n in (3, 4, 5):
        scopes = [(0, 1, 2)] if n == 3 else [tuple((i+j)%n for j in range(3)) for i in range(n)]
        encoding = guarded_parity_rings(n, scopes, [i%2 for i in range(len(scopes))])
        counts = attaining_ring_counts(encoding)
        assert max(counts.values()) == 1
        assert all(len(row) == len(set(map(abs, row))) == 3 for row in counts)
        assert set(Counter(abs(v) for row in counts for v in row).values()) == {5}
        system = FrameTransport(counts)
        m = len(encoding.original)
        formula = fork_formula(system.source)
        assert Counter(map(len, formula.clauses)) == Counter({2: 3*m, 3: m})
        assert len(set(formula.clauses)) == len(formula.clauses)
        requests = fitted_requests(counts)
        assert requests.deficiency == m and requests.loss >= n
        parity = two_scope_word(counts)
        frame = system.from_word(parity.word)
        assert len(parity.omitted) == n and not any(parity.word.values())
        assert frame.compatible_size == frame.maximum_size == 5*m
        assert frame.default_word == frame.legalized
        scores = {label: literal_loss(counts, word) for label, word in centers(counts).items()}
        assert scores["affine forks"] == 0 and scores["transported parity"] == n
        assert all(v >= n for label, v in scores.items() if label != "affine forks")
        print("Mixed rings, old clauses, residual deficit, matching, literal costs",
              n, len(counts), requests.deficiency, frame.maximum_size, scores, flush=True)


def table_checks():
    accepted = rejected = contradictions = 0
    for mask in range(256):
        for gauge in range(8):
            # Use different signed aliases of a bit on different clauses. The ring equations
            # identify the aliases on every model, including a complemented occurrence.
            rows = [(1, 4), (-1, -4), (-2, 5), (2, -5), (-3, 6), (3, -6)]
            for corner in range(8):
                if mask >> corner & 1:
                    continue
                sites = ((-4 if corner & 1 else 1), (5 if corner & 2 else 2), (6 if corner & 4 else 3))
                rows.append(literal_row(sites, corner ^ gauge))
            expected = {bits for bits in product(range(2), repeat=6)
                        if all(any(bits[abs(v)-1] == (v > 0) for v in row) for row in rows)}
            base = {v for v in range(8) if mask >> v & 1}
            affine = not base or all(a ^ b ^ c in base for a in base for b in base for c in base)
            try:
                word = affine_fork_assignment(ForkFormula(tuple(range(1, 7)), tuple(rows)))
            except ValueError:
                assert not affine
                rejected += 1
            else:
                if word is None:
                    assert not expected
                    contradictions += 1
                else:
                    assert tuple(word[v] for v in range(1, 7)) in expected
                    accepted += 1
    assert affine_fork_assignment(ForkFormula((1,), ((),))) is None
    assert affine_fork_assignment(ForkFormula((1,), ((1,), (-1,)))) is None
    print("Signed quotient tables, accepted, unsupported, contradictory",
          2048, accepted, rejected, contradictions, flush=True)


def gap_checks():
    n = 4
    scopes = [tuple((i+j)%n for j in range(3)) for i in range(n)]*2
    for charges, satisfiable in (([1,0,0,1]*2, True), ([0]*n+[1]*n, False)):
        encoding = guarded_parity_rings(n, scopes, charges)
        counts = Counter(encoding.rows)
        word = affine_fork_word(counts)
        assert (word is not None) == satisfiable
        if word is not None:
            assert literal_loss(counts, word) == 0
        least = min(sum(all(bits[(abs(v)-1)%n] == (v < 0) for v in row)
                        for row in encoding.original[2*n:])
                    for bits in product(range(2), repeat=n))
        assert least == (0 if satisfiable else n)
        assert max(map(len, encoding.rings.values())) == 26 and len(counts) == 300*n
    mu = Fraction(405989817103029675, 2**57)
    cost = Fraction(672210690907149225, 2**57)
    epsilon = Fraction(1, 2**40)
    h = 3*epsilon + 5*epsilon/(1-epsilon)
    for denominator, first in ((450, 3110), (750, 5185)):
        def lower(u):
            return (1-epsilon)*(mu-cost*Fraction(denominator-1, denominator)**u
                                -Fraction(15, 2**26)-915*h)
        assert lower(first-1) < Fraction(45, 16) < lower(first)
    print("Matched backbone minima, ring length cap, registered repetition crossings",
          (0, n), 26, (3110, 5185), flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--emit":
        emit(Path(sys.argv[2]))
    elif len(sys.argv) == 3 and sys.argv[1] == "--receive":
        receive(Path(sys.argv[2]))
    elif sys.argv[1:] == ["--tables"]:
        table_checks()
        gap_checks()
    else:
        table_checks()
        gap_checks()
        old_family()
