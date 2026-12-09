"""Read both native formats, then test whether a single inconsistent site suffices."""

from collections import Counter, defaultdict
from hashlib import sha256
from random import Random
from struct import Struct

import z3

from check_partial_cell_words_on_the_deficient_compact_sat_source import best_immovable_packing
from check_positive_probes_and_cyclic_ports_on_the_original_sat_verifier import (
    cyclic_rows, forced_odd_triangles,
)
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from partial_three_shore_sat_words_from_received_cell_choices import partial_matching_word
from rainbow_matchings_in_the_compact_sat_source import printed_rows
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def outer_input(decorated):
    q, triples, _ = cyclic_rows(forced_odd_triangles())
    source, _ = transformed(printed_rows(q, triples), Random(26))
    rows = [row for block in print_native(source, decorated)[2] for row in block]
    Random(5331).shuffle(rows)
    return tuple(rows)


def literal_loss(rows, word):
    return sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in rows)


def verify_votes(source, labels, word):
    counts = defaultdict(list)
    for row in source:
        scope = tuple(sorted(map(abs, row)))
        label = {v: (labels[scope] >> i) & 1 for i, v in enumerate(scope)}
        assert literal_loss((row,), label) == 0
        for v, bit in label.items():
            counts[v].append(bit)
    assert set(counts) == set(word)
    votes = {v: sum(bits) for v, bits in counts.items()}
    assert all(len(bits) == 5 and word[v] == (votes[v] >= 3) for v, bits in counts.items())
    histogram = Counter(min(x, 5-x) for x in votes.values())
    return tuple(histogram[j] for j in range(3))


def single_site_relaxation(source):
    """Give one named site arbitrary behavior in both of its outside rows."""
    scopes = Counter(tuple(sorted(map(abs, row))) for row in source)
    core_degree = Counter(v for scope, count in scopes.items() if count == 3 for v in scope)
    assert set(scopes.values()) == {1, 3} and set(core_degree.values()) == {1}
    ordinary = {v: z3.Bool(f"v{v}") for v in core_degree}
    damaged = {v: z3.Bool(f"d{v}") for v in core_degree}
    solver = z3.SolverFor("QF_FD")
    solver.add(z3.AtMost(*damaged.values(), 1))
    for row in source:
        scope = tuple(sorted(map(abs, row)))
        terms = [ordinary[v] if v > 0 else z3.Not(ordinary[-v]) for v in row]
        if scopes[scope] == 1:
            terms.extend(damaged[v] for v in scope)
        solver.add(z3.Or(terms))
    decision = solver.check()
    if decision == z3.sat:
        print("single site", [v for v, bit in damaged.items() if z3.is_true(solver.model()[bit])])
    return str(decision)


def receive(printed):
    digest = sha256()
    row_bytes = Struct("<iii")
    for row in printed:
        digest.update(row_bytes.pack(*row))
    source, decor, mapping = recover_printed_junctions(printed)
    result = partial_matching_word(source)
    model = result.cells.model
    extension, fits = best_immovable_packing(model, result.packing)
    packing_word = model.old_word(extension)
    assert result.deficiency == 2 and sorted(fits) == [(21, 8)]*2
    names = {abs(lit) for row in printed for lit in row}
    reports = []
    for word, labels in ((result.word, result.labels), (result.layer_word, result.layer_labels),
                         (packing_word, model.source.labels.nearest_labels(packing_word))):
        histogram = verify_votes(source, labels, word)
        price = literal_loss(source, word)
        complete = _physical_word(printed, source, decor, mapping, word, price)
        assert complete.keys() == names and set(complete.values()) <= {0, 1}
        assert literal_loss(printed, complete) == price
        reports.append((price, histogram, sha256(bytes(complete[v] for v in sorted(names))).hexdigest()))
    assert [r[0] for r in reports] == [2, 4, 4]
    assert reports[0][1] == (3400, 2, 0) and reports[1][1] == (3400, 0, 2)
    print("native", decor, len(printed), len(names), digest.hexdigest(), reports, flush=True)
    verdict = single_site_relaxation(source)
    print("single inconsistent site", decor, verdict, flush=True)
    return reports, verdict


if __name__ == "__main__":
    runs = [receive(outer_input(decorated)) for decorated in (False, True)]
    assert all(verdict == "unsat" for _, verdict in runs)
