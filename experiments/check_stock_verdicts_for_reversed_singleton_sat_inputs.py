"""Read the signed target, run stock, and check every bit in each side-three Hall word."""

import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from check_a_single_stock_file_on_signed_path_projections import hall_vertices, header_body, read_board
from check_one_degree_file_on_original_matching_supergraphs import STOCK_SOURCE, co_graph, dimacs_rows, score_repair, stock
from coherent_entry_selection_on_a_matching_with_one_extra_cell import choose_mask
from deficient_reference_boards_for_singleton_sat_proofs import four_bridges, spoke_mask, spokes
from fixed_permission_masks_on_numbered_matching_supergraphs import masked_file
from locally_writing_matching_masks_from_sat_assignment_tests import board, satisfies
from naming_hall_cliques_on_positive_cross_permissions import hall_clique
from one_permissive_pivot_file_for_minimal_missing_matchings import build
from selecting_one_permission_mask_from_original_matching_entries import perfect_matching
from unlabelled_degree_histogram_in_one_matching_proof import build as histogram


def formula_with_words(words):
    return tuple(tuple(-j if w >> (j - 1) & 1 else j for j in (1, 2))
                 for w in range(4) if w not in words)


def run(upstream, root):
    assert sha256((upstream / "drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    n = 3
    full = (1 << (n * n)) - 1
    host, base, _ = build(n)
    body, rows = header_body(host)
    native_names = len(host.fields) + 3 * len(host.permissions)
    hall = hall_clique(n)
    base_path = root / "base.drat"
    base.dump(base_path)
    base_bytes = base_path.read_bytes()
    pads = {row for i, row in enumerate(host.printed_permissions((1,) * len(host.permissions)))
            if i % 8 != 7}
    _, hist, _ = histogram(n, 1)
    hist_path = root / "hist.drat"
    hist.dump(hist_path)
    del hist
    proof = {}
    results = {}
    rng = np.random.default_rng(10429)

    def file_for(keep):
        if keep not in proof:
            file, prefix = masked_file(host, base, n, keep)
            assert pads.isdisjoint(row for deleted, row in file.ops if deleted)
            out = root / f"mask-{keep}.drat"
            file.dump(out)
            additions = "".join("d " + " ".join(map(str, row)) + " 0\n" for row in prefix).encode()
            assert out.read_bytes() == additions + base_bytes
            proof[keep] = out
        return proof[keep]

    for layout in ("spokes", "four-bridges"):
        for words in ((), (0,), (1,), (2,), (3,), (0, 3), (0, 1, 2, 3)):
            source = formula_with_words(words)
            truth = lambda w: satisfies(source, w)
            if layout == "spokes":
                z = board(n, lambda i, j: spokes(n, 4, i, j, truth))
            else:
                z = board(n, lambda i, j: four_bridges(4, i, j, truth))
            path = root / f"original-{z}.cnf"
            path.write_bytes(body + dimacs_rows(host.printed_permissions(co_graph(n, z))))
            received = read_board(host, n, path, len(body))
            assert received == z

            def verdict(proof_path):
                key = z, proof_path
                if key not in results:
                    results[key] = stock(upstream / "drat-trim", path, proof_path, ("-f", "-I"))[0]
                return results[key]

            def read(i, j):
                return bool(received >> (n * i + j) & 1)

            matrix = tuple(tuple(read(i, j) for j in range(n)) for i in range(n))
            matched = perfect_matching(n, received)
            baseline = verdict(file_for(matched))
            assert baseline == bool(matched)
            vertices = hall_vertices(hall, full ^ received)
            assert bool(vertices) == (not baseline)
            digest = sha256(path.read_bytes()).hexdigest()
            word_digest = None
            if vertices:
                word = host.lift({i + 1 for i in vertices})
                word.extend(bytes(3 * len(host.permissions)))
                assert score_repair(path, word, expected_rows=rows) == (digest, rows)
                word_digest = sha256(word[1:]).hexdigest()

            named = []
            if layout == "spokes":
                def tracked(i, j):
                    named.append(n * i + j)
                    return read(i, j)
                fixed = spoke_mask(n, tracked)
                assert verdict(file_for(fixed)) == bool(words)
            thin_axes = all(sum(line) <= 2 for line in (*matrix, *zip(*matrix)))
            returned = accepted = None
            if thin_axes:
                returned, _, _, _ = choose_mask(matrix, rng)
                accepted = verdict(file_for(returned))
                if len(words) <= 1:
                    assert accepted == bool(words)
            fixed_hist = verdict(hist_path)
            if len(words) == 1:
                assert baseline and fixed_hist
            if layout == "four-bridges" and len(words) == 4:
                assert not baseline and not accepted
            print("Layout, source words, missing board, returned mask/stock, matching/stock,"
                  " histogram, original reads for spokes, Hall names, tape and word sha256:",
                  layout, words, z, (returned, accepted), (matched, baseline), fixed_hist,
                  named, sorted(i + 1 for i in vertices), digest, word_digest, flush=True)
    print("Distinct stock checks, original variables/clauses, protected pads:",
          len(results), native_names, rows, len(pads), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="reversed-sat-matching-") as temp:
        run(args.upstream.resolve(), Path(temp))
