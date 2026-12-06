"""Check common binary axes, unprinted right coordinates and the received native words."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys

from affine_tables_after_signed_fork_cycles import (affine_fork_assignment, affine_fork_numbered_pair,
                                                    contracted_fork_tables)
from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from binary_fork_projection_on_numbered_sat import ForkFormula, fork_formula, projected_numbered_pair
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW, file_digest, native_score
from check_signed_fork_cycles_on_numbered_sat import centers, emit_comparison
from coupled_hidden_coordinates_on_three_choice_fork_rings import hidden_shore_records, hidden_shore_rings
from direct_native_costs_on_pooled_numbered_sat_stars import numbered_native_pair
from forest_phase_characters import basis, echelon, reduce_form
from identical_fork_requests_in_signed_sat_scopes import numbered_request_pair
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from odd_right_characters_from_recovered_signed_sat_domains import numbered_odd_character_word
from ordered_connected_words_from_weighted_signed_cuts import verified_ordered_cut_pair
from parity_frames_on_two_link_sat_sources import transported_parity_word
from reading_forbidden_flats_between_signed_fork_cycles import (common_plane_coordinates, flat_fork_assignment,
                                                               flat_fork_numbered_pair, flat_fork_word,
                                                               forbidden_planes, solve_common_planes)
from reading_signed_sat_multiplicities_with_two_calibrated_banks import numbered_occurrence_comparisons
from separating_mixed_services_on_numbered_sat import numbered_service_pair


def coordinate_tests():
    for dim, cap in ((3, 7), (4, 4)):
        points = tuple(range(1, 1 << dim))
        planes = sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(points, 2)})
        covers = []
        for axes in combinations(points, dim):
            if len(basis(axes)) == dim:
                cover = sum(1 << j for j, p in enumerate(planes) if len(set(p).intersection(axes)) == 2)
                covers.append(cover)
        seen = passed = 0
        for size in range(cap+1):
            for choice in combinations(range(len(planes)), size):
                mask = sum(1 << i for i in choice)
                expected = any(s & mask == mask for s in covers)
                selected = [planes[i] for i in choice]
                try:
                    fitted = common_plane_coordinates(selected)
                except ValueError:
                    assert not expected
                else:
                    assert expected
                    assert all(set(fitted[p]) <= set(p) and len(fitted[p]) == 2 for p in selected)
                    passed += 1
                seen += 1
        print("Dimension, supplied bases, tested plane families, compatible", dim, len(covers), seen, passed)
    for planes, fragment in (([(1,2,3), (1,4,5), (2,8,10), (3,16,19)], "intersections"),
                             ([(1,2,3), (4,8,12), (5,10,15)], "dimension")):
        try:
            common_plane_coordinates(planes)
        except ValueError as exc:
            assert fragment in str(exc)
        else:
            raise AssertionError("incompatible planes accepted")


def small_source():
    return ((0, 1),), {(0, 0): [(0, 0)], (1, 0): [(1, 1)]}


def binary_table_tests():
    neighbors = ((0, 1), (0, 1))
    edges = tuple((v, r) for r, part in enumerate(neighbors) for v in part)
    accepted = 0
    for holes in product(range(4), repeat=4):
        blocked = {e: [(h & 1, h >> 1)] for e, h in zip(edges, holes)}
        n, body = hidden_shore_records(neighbors, blocked)
        formula = ForkFormula(tuple(range(1, n+1)), body)
        bits = flat_fork_assignment(formula)
        legal = [x for x in range(16) if all(
            (x >> v & 1, x >> (2+r) & 1) not in blocked[v, r] for v, r in edges)]
        assert bool(legal) == (bits is not None)
        if bits is not None:
            assert all(any(bits[abs(v)] == (v > 0) for v in row) for row in body)
            accepted += 1
    # Multiple affine offsets on one and the same normal plane must stay separate.
    plane = [((1, a), (2, b)) for a, b in product(range(2), repeat=2)]
    assert solve_common_planes((), plane) is None
    for omitted in plane:
        actual = solve_common_planes((), [e for e in plane if e != omitted])
        assert actual & 3 == omitted[0][1] + 2*omitted[1][1]
    print("Signed square tables, satisfiable, repeated-plane exclusions", 256, accepted, 5)


def source_tests():
    for size, degree in ((1, 2), (3, 3), (4, 3), (8, 4)):
        if size == 1:
            neighbors, blocked = small_source()
        else:
            neighbors = tuple(tuple((v+i) % size for i in range(degree)) for v in range(size))
            blocked = {(v,r): [((v+r)%2, r%2)] for r, part in enumerate(neighbors) for v in part}
        count, body = hidden_shore_records(neighbors, blocked)
        raw = ForkFormula(tuple(range(1, count+1)), body)
        names, _, tables = contracted_fork_tables(raw)
        eq, events = forbidden_planes(tables)
        echel = echelon(eq)
        measured = {reduce_form(1 << abs(v), 0, echel)[0] for v in names.values()}
        planes = [tuple(sorted((a, b, a ^ b))) for ((a, _), (b, _)) in events]
        pairs = common_plane_coordinates(planes)
        axes = set().union(*map(set, pairs.values()))
        assert len(planes) == sum(map(len, neighbors)) and len(axes - measured) == size
        encoding = hidden_shore_rings(neighbors, blocked)
        counts = Counter(encoding.rows)
        source = BinaryLowSource(counts)
        form = fork_formula(source)
        assert all(len(row) == len(set(map(abs, row))) == 3 for row in counts)
        assert set(Counter(abs(v) for row in counts for v in row).values()) == {5}
        assert set(counts.values()) == {1}
        try:
            affine_fork_assignment(form)
        except ValueError as exc:
            assert "nonaffine" in str(exc)
        else:
            raise AssertionError("the earlier affine solver accepted an unfilled binary hole")
        assert source.cost(flat_fork_word(counts)) == 0
        print("Hidden vertices, degree, original clauses, normal planes, recovered absent axes",
              size, degree, len(counts), len(pairs), len(axes - measured), flush=True)


def read_centers(counts):
    return centers(counts, flat_fork_word, "binary flats")


def emit(folder):
    emit_comparison(folder, hidden_shore_rings(*small_source()), read_centers,
                    "binary flats", "hidden-flat", 2, 20)


def receive(path, kind):
    digest = file_digest(path)
    printed = tuple(ROW.iter_unpack(path.read_bytes()))
    names = {abs(v) for row in printed for v in row}
    sizes = {"9b30cfa5ff6722d13b714bdc0986afed04229725997161785008f11d63bb689f": 1183320,
             "ba02629d75c56a86295314cfaba7b8a78360fad0bf727881b7af2501a6bb140a": 1557000}
    assert sizes[digest] == len(printed)
    source, _ = record_from_native(printed)
    cutoff = Fraction(45*len(source.stars), 16)
    assert len(source.stars) == 2076
    print("Received", path.name, digest, len(printed), len(names), cutoff, flush=True)
    if kind == "centers":
        cache = {}
        def choose(counts, label):
            key = tuple(sorted(counts.items()))
            if key not in cache:
                cache[key] = read_centers(counts)
            return cache[key][label]
        labels = ("safe slots", "request matching", "transported requests", "transported parity", "binary flats")
        readers = {s: (lambda counts, s=s: choose(counts, s)) for s in labels}
        best = {}
        lengths = []
        for chart in numbered_occurrence_comparisons(printed, additional_centers=readers):
            lengths.append(chart.length)
            for name, pair in chart.readouts.items():
                scores = tuple(native_score(printed, names, w) for w, _ in pair)
                assert scores == tuple(c for _, c in pair)
                if name not in best or max(scores) < max(best[name]):
                    best[name] = scores
        assert set(lengths) == {None, 1} and best["binary flats"] == (0, 0)
        assert all(min(best[s]) > cutoff for s in labels[:-1])
        print("Measured centers", best, flush=True)
        return
    if kind == "odd":
        word, cost = numbered_odd_character_word(printed, 4)
        assert native_score(printed, names, word) == cost
        print("Public odd-character word", cost, flush=True)
        return
    readers = {"flats": lambda: flat_fork_numbered_pair(printed, 4),
               "affine": lambda: affine_fork_numbered_pair(printed, 4),
               "request": lambda: numbered_request_pair(printed, 4),
               "parity": lambda: numbered_service_pair(printed, 4, transported_parity_word),
               "projected": lambda: projected_numbered_pair(printed, 4),
               "bank": lambda: numbered_bank_pair(printed),
               "ordered cut": lambda: verified_ordered_cut_pair(printed),
               "native factor": lambda: numbered_native_pair(printed)}
    pair = readers[kind]()
    actual = tuple(native_score(printed, names, w) for w in pair.words)
    assert actual == pair.costs
    if kind == "flats":
        assert actual == (0, 0)
    print("Public entry", kind, getattr(pair, "method", None), actual, flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--emit":
        emit(Path(sys.argv[2]))
    elif len(sys.argv) == 4 and sys.argv[1] == "--receive":
        receive(Path(sys.argv[2]), sys.argv[3])
    else:
        coordinate_tests()
        binary_table_tests()
        source_tests()
