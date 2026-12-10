"""Read the original signs, simulate the coherent circuit, and check the emitted proof."""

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
from check_one_stock_file_on_minimal_missing_matchings import written_checker
from coherent_entry_selection_on_a_matching_with_one_extra_cell import choose_mask
from fixed_permission_masks_on_numbered_matching_supergraphs import masked_file
from one_permissive_pivot_file_for_minimal_missing_matchings import build
from unlabelled_degree_histogram_in_one_matching_proof import build as histogram


def run(upstream, directory):
    assert sha256((upstream / "drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    program = upstream / "drat-trim"
    written = written_checker(upstream, directory)
    host, base, _ = build(4)
    base_path = directory / "base.drat"
    base.dump(base_path)
    base_bytes = base_path.read_bytes()
    _, special, _ = histogram(4, 1)
    special_path = directory / "one-extra.drat"
    special.dump(special_path)
    del special
    n = 4
    full = (1 << (n*n)) - 1
    p, a, b = 16920, 1, 2
    column_a, column_b = 0, 1
    z0 = p | (1 << (n*a + column_b))
    z1 = (z0 ^ (1 << (n*b + column_b))) | (1 << (n*b + column_a))
    repair = z0 ^ (1 << 3)
    names = len(host.fields) + 3*len(host.permissions)
    clauses = len(host.clauses) + 8*len(host.permissions)
    body = f"p cnf {names} {clauses}\n".encode("ascii") + dimacs_rows(host.clauses)
    pads = {row for i, row in enumerate(host.printed_permissions((1,) * len(host.permissions))) if i % 8 != 7}
    rng = np.random.default_rng(43198)
    selected = {}
    inputs = {}
    for z in (z0, z1, p, repair):
        received = directory / f"original-{z}.cnf"
        received.write_bytes(body + dimacs_rows(host.printed_permissions(co_graph(n, z))))
        inputs[z] = received
        digest = sha256(received.read_bytes()).hexdigest()
        probe = {}

        def simulate(side, read):
            board = tuple(tuple(read(i, j) for j in range(side)) for i in range(side))
            keep, masses, leak, queries = choose_mask(board, rng)
            probe.update(queries=queries, leak=leak, masses=masses)
            return keep

        keep, trace, indexing = execute_reader(received, host, len(body), simulate)
        assert len(trace) == n*n and len({q[2] for q in trace}) == n*n
        if z in (z0, repair):
            assert full ^ keep == (1 << (n*a + column_b))
        elif z == z1:
            assert full ^ keep == (1 << (n*a + column_a))
        else:
            assert keep == full
        proof, prologue = masked_file(host, base, n, keep)
        assert len(prologue) == (0 if keep == full else 2)
        assert len(pads) == 315 and pads.isdisjoint(row for deleted, row in proof.ops if deleted)
        outfile = directory / f"selected-{keep}.drat"
        proof.dump(outfile)
        assert outfile.read_bytes() == (
            b"".join(("d " + " ".join(map(str, row)) + " 0\n").encode() for row in prologue) + base_bytes
        )
        selected[z] = outfile
        verified, _ = stock(program, received, outfile, ("-f", "-I"))
        conventional, _ = stock(written, received, outfile, ("-f", "-I"))
        old, _ = stock(program, received, base_path, ("-f", "-I"))
        hist, _ = stock(program, received, special_path, ("-f", "-I"))
        assert verified == (z != repair) and not conventional and old == (z == p)
        if z in (z0, z1):
            assert hist
        hall, word = read_hall_word(received, host)
        word_digest = None
        if z == repair:
            assert hall and score_repair(received, word, expected_rows=clauses) == (digest, clauses)
            word_digest = sha256(word[1:]).hexdigest()
            assert not hist
        else:
            assert not hall
        assert sha256(received.read_bytes()).hexdigest() == digest
        print("Original board, returned mask, prologue, dense simulator reads, coherent query cap,"
              " indexed tail bytes, stock/written/base/histogram, original and word SHA-256, Hall set:",
              z, keep, len(prologue), len(trace), probe["queries"], indexing,
              (verified, conventional, old, hist), digest, word_digest, sorted(hall), flush=True)
    assert selected[z0] == selected[repair] and selected[z0] != selected[z1]
    for input_z, file_z in ((z0, z1), (z1, z0)):
        assert not stock(program, inputs[input_z], selected[file_z], ("-f", "-I"))[0]
    print("Exchanged selected files both reject; named bits and clauses in the SAT repair:", names, clauses)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="single-exception-mask-") as root:
        run(args.upstream.resolve(), Path(root))
