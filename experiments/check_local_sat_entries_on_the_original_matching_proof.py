"""Score ordinary SAT predicates compiled to the original side-four signed print."""

import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from check_a_single_threshold_unit_on_the_protected_matching_histogram import read_hall_word
from check_one_adaptively_selected_mask_on_original_matching_clauses import execute_reader
from check_one_degree_file_on_original_matching_supergraphs import (
    STOCK_SOURCE, co_graph, dimacs_rows, score_repair, stock,
)
from coherent_entry_selection_on_a_matching_with_one_extra_cell import choose_mask
from fixed_permission_masks_on_numbered_matching_supergraphs import masked_file, permutation_edges
from locally_writing_matching_masks_from_sat_assignment_tests import (
    board, decode_rectangle, grouped_entry, satisfies, split_rectangle,
)
from one_permissive_pivot_file_for_minimal_missing_matchings import build
from unlabelled_degree_histogram_in_one_matching_proof import build as histogram


def run(upstream, root):
    assert sha256((upstream / "drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    checker = upstream / "drat-trim"
    side, variables = 4, 2
    identity = permutation_edges(range(side))
    full = (1 << (side * side)) - 1
    host, base, _ = build(side)
    names = len(host.fields) + 3 * len(host.permissions)
    clauses = len(host.clauses) + 8 * len(host.permissions)
    body = f"p cnf {names} {clauses}\n".encode() + dimacs_rows(host.clauses)
    pads = {row for i, row in enumerate(host.printed_permissions((1,) * len(host.permissions)))
            if i % 8 != 7}
    assert len(pads) == 315
    base_path = root / "base.drat"
    base.dump(base_path)
    base_bytes = base_path.read_bytes()
    _, hist, _ = histogram(side, 1)
    histogram_path = root / "histogram.drat"
    hist.dump(histogram_path)
    del hist
    rng = np.random.default_rng(35881)
    masks = {}

    def file_for(keep):
        if keep not in masks:
            file, prefix = masked_file(host, base, side, keep)
            path = root / f"{keep}.drat"
            file.dump(path)
            assert pads.isdisjoint(row for deleted, row in file.ops if deleted)
            added = "".join("d " + " ".join(map(str, row)) + " 0\n" for row in prefix).encode()
            assert path.read_bytes() == added + base_bytes
            masks[keep] = path
        return masks[keep]

    empty = ((1,), (-1,))
    singleton = ((-1,), (2,))
    multiple = ((1,),)
    cases = (("rectangle", empty), ("rectangle", singleton), ("rectangle", multiple),
             ("hub", singleton), ("hub", multiple))
    for layout, formula in cases:
        words = [w for w in range(1 << variables) if satisfies(formula, w)]

        def entry(i, j):
            def predicate(w):
                return satisfies(formula, w)
            if layout == "rectangle":
                return split_rectangle(variables, i, j, predicate)
            return grouped_entry(variables, side, i, j, predicate, hub=True)

        z = board(side, entry)
        received = root / f"original-{z}.cnf"
        received.write_bytes(body + dimacs_rows(host.printed_permissions(co_graph(side, z))))
        digest = sha256(received.read_bytes()).hexdigest()
        hall, assignment = read_hall_word(received, host)
        multiple_groups = layout == "hub" and len(words) == 2
        assert bool(hall) == multiple_groups
        old_bit = stock(checker, received, file_for(identity), ("-f", "-I"))[0]
        ordinary = stock(checker, received, base_path, ("-f", "-I"))[0]
        special = stock(checker, received, histogram_path, ("-f", "-I"))[0]
        assert old_bit == (layout == "rectangle") and ordinary == (not words)
        selected = witness = word_digest = None
        if len(words) <= 1:
            def simulated(n, read):
                table = tuple(tuple(read(i, j) for j in range(n)) for i in range(n))
                return choose_mask(table, rng)[0]

            selected, trace, _ = execute_reader(received, host, len(body), simulated)
            assert len(trace) == side * side and stock(checker, received, file_for(selected), ("-f", "-I"))[0]
            if layout == "rectangle":
                missing = full ^ selected
                assert missing.bit_count() == len(words)
                witness = decode_rectangle(variables, side, missing.bit_length() - 1 if missing else None)
                assert ([witness] if witness is not None else []) == words
                if witness is not None:
                    assert satisfies(formula, witness)
            else:
                assert selected == full ^ 1
            if words:
                assert special
        if hall:
            assert score_repair(received, assignment, expected_rows=clauses) == (digest, clauses)
            word_digest = sha256(assignment[1:]).hexdigest()
            assert not special and not stock(checker, received, file_for(full ^ 1), ("-f", "-I"))[0]
        print("Layout, satisfying words, missing board, identity/base/histogram, canonical mask,"
              " decoded source witness, Hall vertices, original/word sha256:",
              layout, words, z, (old_bit, ordinary, special), selected, witness,
              sorted(hall), digest, word_digest, flush=True)
    print("Original names/clauses/pads, distinct selected and comparator files:", names, clauses,
          len(pads), len(masks), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", required=True, type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="assignment-local-matching-") as temporary:
        run(args.upstream.resolve(), Path(temporary))
