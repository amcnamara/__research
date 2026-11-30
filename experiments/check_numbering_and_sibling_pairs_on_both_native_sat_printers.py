"""Trace opposite signed Max-3SAT-5 inputs, socket branches, native paths and measured rows."""

from collections import Counter
from itertools import product
from random import Random
from unittest.mock import patch

import repeated_star_parities_in_the_signed_socket_lift as checked
from balanced_pivot_degree_reduction import section_layout, section_rows
from check_literal_folded_rows_and_clone_soundness import expand_bit_table, fold
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, balanced_fallback
from exterior_pair_waves_before_pivot_repair import role_rows
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native, record_source
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, rename_marks, row_marks
from recovering_signed_five_row_paths import recover_printed_junctions
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def raw_formula(omit_corner):
    """All eight corners with occurrence splitting, cyclic padded implications and degree fill."""
    rows = []
    for corner in range(8):
        signs = 6 if corner == 0 and omit_corner else 7 ^ corner
        rows.append(tuple((8 * i + corner + 1) * (-1 if signs >> i & 1 else 1)
                          for i in range(3)))
    for site in range(24):
        successor = (site // 8) * 8 + (site + 1) % 8 + 1
        pad = site + 25
        rows.extend(((-site - 1, successor, pad), (-site - 1, successor, -pad)))
    for a in range(25, 49, 3):
        rows.extend(((a, a+1, a+2), (-a, a+1, a+2), (a, -a-1, a+2)))
    return tuple(rows)


def verify_raw_pair():
    yes, no = raw_formula(True), raw_formula(False)
    assert len(yes) == len(no) == 80
    assert [tuple(map(abs, row)) for row in yes] == [tuple(map(abs, row)) for row in no]
    assert sum(a != b for p, q in zip(yes, no) for a, b in zip(p, q)) == 1
    counts = Counter(abs(v) for row in no for v in row)
    assert len(counts) == 48 and set(counts.values()) == {5}
    assert all(len(set(map(abs, row))) == 3 for row in no)
    reachable = {1}
    while True:
        enlarged = reachable.union(*(set(map(abs, row)) for row in no
                                     if any(abs(v) in reachable for v in row)))
        if enlarged == reachable:
            break
        reachable = enlarged
    assert reachable == set(counts)
    # Every zero-loss link forces an implication; the three directed cycles force constancy.
    for a, b in product((0, 1), repeat=2):
        for pad in (0, 1):
            cost = literal_score(((-1, 2, 3), (-1, 2, -3)), {1:a, 2:b, 3:pad})
            assert cost == int(a > b)
    costs = []
    for rows in (yes, no):
        scores = []
        for values in product((0, 1), repeat=3):
            word = {v:values[(v-1)//8] if v <= 24 else 1 for v in counts}
            scores.append(literal_score(rows, word))
        costs.append(min(scores))
    assert costs == [0, 1]
    return costs


def supported_section(rows):
    """One addressed 15+15 tuple at the first old left variable, using only raw signed rows.

    Use the positive-probability no-optional-flips atoms of the one-coordinate inner test.
    All sampled occurrences share the numbered left query. The optional schedule can be
    any strictly positive noise below one. The finite slice does not enumerate global
    tuple multiplicities or claim the asymptotic hardness gap at one repetition.
    """
    variable = min(map(abs, rows[0]))
    old_names = {}
    sides = ([], [])
    domain_checks = 0
    for row in rows:
        scope = tuple(sorted(map(abs, row)))
        if variable not in scope:
            continue
        missing = sum(1 << scope.index(-v) for v in row if v < 0)
        allowed = 255 ^ (1 << missing)
        for negative, f in enumerate((1, 2)):
            left = expand_bit_table(f, scope.index(variable))
            for raw in (0, 3, 42, 85):
                first = raw & allowed
                second = first ^ (allowed & ~left)
                pair = []
                for table in (first, second):
                    address, negate = fold(table, allowed)
                    name = old_names.setdefault((scope, address), len(old_names) + 1)
                    pair.append(-name if negate else name)
                    assert (address ^ (allowed if negate else 0)) == table
                assert abs(pair[0]) != abs(pair[1])
                assert allowed & ~(left | first | second) == 0
                sides[negative].append(tuple(pair))
                domain_checks += allowed.bit_count()
    assert len(sides[0]) == len(sides[1]) == 20
    pivot = len(old_names) + 1
    balanced = {pivot:sides}
    indices = tuple((37 * j + 11) % 61 for j in range(60))
    starts = section_layout(balanced, 61)
    rows = section_rows([side[(7 * i) % len(side)] for side in sides for i in range(15)],
                        indices, starts, 1 + max(starts.values()) + 61)
    frame = tuple(endpoint for _, a, b in rows for endpoint in (a, b))
    assert len(set(map(abs, frame))) == 60
    return frame, tuple(old_names), domain_checks


def shuffled_clauses(printed, rng):
    rows = []
    for row in printed:
        local = list(row)
        rng.shuffle(local)
        rows.append(tuple(local))
    rng.shuffle(rows)
    return tuple(rows)


def native_round_trip(rows, decorated, rng, *, scrambled=True):
    original = record_source(rows)
    anchor, _, blocks = print_native(rows, decorated)
    literal = tuple(row for block in blocks for row in block)
    observed = shuffled_clauses(literal, rng)
    from_names, kind = record_from_native(observed)
    assert kind == decorated and from_names == original
    authorized = row_marks(rows, compiled=True, designation={s.pivot for s in original.stars})
    assert original.marks == authorized
    raw, actual_kind, mapping = recover_printed_junctions(observed)
    assert actual_kind == decorated and raw == original.rows
    names = {abs(v) for row in raw for v in row}
    costs = []
    for word in (dict.fromkeys(names, 0), {v:(v % 7 < 3) for v in names}):
        old = literal_score(raw, word)
        native = _physical_word(observed, raw, decorated, mapping, word, old)
        assert literal_score(observed, native) == old
        costs.append(old)
    transferred = 0
    if scrambled:
        disguised, names = transformed(literal, rng)
        decoded, alternate_kind, _ = recover_printed_junctions(disguised)
        assert alternate_kind == decorated
        tags = rename_marks(original.marks, names)
        pivot_order = [abs(names[s.pivot]) for s in original.stars]
        checks = MarkedComparisons(decoded, tags, set(pivot_order))
        for (p, q), j in zip(original.sibling_pairs, range(0, len(pivot_order), 2)):
            assert (abs(names[p]), abs(names[q])) == tuple(pivot_order[j:j+2])
        for star in original.stars:
            mask, target = checks.probes[abs(names[star.pivot])]
            endpoints = [v for i in (star.positive_row, star.negative_row)
                         for v in original.rows[i][1:]]
            new_names = {abs(names[abs(v)]) for v in endpoints}
            assert {name for i, name in enumerate(checks.sampler.names) if mask >> i & 1} == new_names
            expected = 1 ^ (sum((v < 0) ^ (names[abs(v)] < 0) for v in endpoints) % 2)
            assert target == expected
            transferred += 1
    return len(literal), len(original.sibling_pairs), transferred, costs, anchor


def miniatures():
    reports = []
    frames = []
    for omit in (True, False):
        frame, names, domain_checks = supported_section(raw_formula(omit))
        frames.append((frame, names))
        # Actual regularization code, with finite sizing and the geometry cutoff reduced.
        with patch.object(checked, "DEGREE", 64), patch.object(checked, "sizing", return_value=(128, 2, 0)):
            rows = tuple(checked.regularized_rows([frame], Random(78421)))
        assert len(rows) == 30 * 256
        expected = SocketLift((frame, tuple(-v for v in frame)), 128, 64, Random(78421), by_sign=True)
        assert rows == tuple(ordinary_rows(tuple(expected.materialize())))
        for j in range(0, len(expected.labels), 2):
            assert j // 128 == (j+1) // 128
        for decorated in (False, True):
            reports.append((omit, decorated, domain_checks,
                            native_round_trip(rows, decorated, Random(9180 + decorated))))
    assert frames[0][0] != frames[1][0] and set(frames[0][1]) != set(frames[1][1])
    return reports


def branch_routes():
    frame = tuple(range(1, 61))

    class RejectRange:
        def getrandbits(self, width):
            return (1 << width) - 1

    results = []
    for label, degree, sizing, rng in (
            ("shuffle cap", 4, (4, 2, 0), RejectRange()),
            ("short cycle budget", 4, (4, 4, 0), Random(17)),
            ("full-block rank", 4, (4, 2, 0), Random(17))):
        with patch.object(checked, "DEGREE", degree), patch.object(checked, "sizing", return_value=sizing):
            with patch.object(checked, "disjoint_repairs", wraps=checked.disjoint_repairs) as repairs, \
                 patch.object(checked, "copy_kernel", wraps=checked.copy_kernel) as kernel:
                output = tuple(checked.regularized_rows([frame], rng))
        assert output == tuple(balanced_fallback(degree))
        assert (repairs.call_count, kernel.call_count) == {
            "shuffle cap":(0, 0), "short cycle budget":(1, 0), "full-block rank":(1, 1)}[label]
        results.append(label)
    # The connected-base/full-kernel theorem makes this final defensive check redundant on
    # legal accepted layouts. Fault injection exercises its fallback path without claiming
    # this is an additional positive-probability event.
    with patch.object(checked, "DEGREE", 64), patch.object(checked, "sizing", return_value=(128, 2, 0)), \
         patch.object(checked, "ball", return_value={-1:0}) as connectivity:
        output = tuple(checked.regularized_rows([frame], Random(78421)))
    assert connectivity.call_count == 1 and output == tuple(balanced_fallback(64))
    return results


def fallback_row(degree, address):
    n = 30 * ((degree + 29) // 30)
    offset, head = divmod(address, n)
    if not 0 <= offset < degree:
        raise ValueError("address outside fallback")
    p = 2*n + 1 + address // 30
    a, b = 1 + (head-offset) % n, 1 + n + head
    return (p if head % 2 else -p, -a if offset % 2 else a, -b if (head + offset) % 2 else b)


def fallback_controls():
    rows = tuple(balanced_fallback(60))
    assert rows == tuple(fallback_row(60, i) for i in range(3600))
    receipts = [native_round_trip(rows, kind, Random(9603 + kind)) for kind in (False, True)]
    assert all(r[3][0] == 0 for r in receipts)
    marks = record_source(rows)
    assert any((star.positive_row % 30, star.negative_row % 30)
               != (j % 225 // 15, 15 + j % 15) for j, star in enumerate(marks.stars))
    n = DEGREE
    assert n % 60 == 0 and n // 30 == 119044
    total = n*n // 30
    which = set(range(450)) | {total-1, total-2}
    for offset in (0, 1, n//2, n-1):
        for block in (0, 1, n//30-2, n//30-1):
            which.add(offset * (n//30) + block)
    controls = 0
    for j in sorted(which):
        first = [fallback_row(n, 30*j+i) for i in range(30)]
        mate = [fallback_row(n, 30*(j^1)+i) for i in range(30)]
        def signature(row):
            p, a, b = row
            return p < 0, a < 0, (abs(a)-1) % 30, b < 0, (abs(b)-n-1) % 30
        assert list(map(signature, first)) == list(map(signature, mate))
        assert all(sum(v < 0 for v in row) % 2 == 1 for row in first)
        left, right = divmod(j % 225, 15)
        assert first[2*left+1][0] > 0 > first[2*right][0]
        controls += len(first)
    return receipts, controls


if __name__ == "__main__":
    print("Connected opposite signed five-occurrence raw optima", verify_raw_pair(), flush=True)
    print("Literal shuffle, short-cycle, rank and defensive connectivity routes", branch_routes(), flush=True)
    for result in miniatures():
        print("Raw promise, native kind, local cells, full rows, pairs, transported marks, scores, anchor",
              result, flush=True)
    print("Fixed fallback full streams and original-degree addressed rows", fallback_controls(), flush=True)
