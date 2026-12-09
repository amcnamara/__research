"""Check unlabelled row counts against protected proofs on the original CNF."""

import argparse
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from check_actual_pivots_in_known_degree_matching_files import read_pivots
from check_one_degree_file_on_original_matching_supergraphs import (
    STOCK_SOURCE, co_graph, dimacs_rows, full_word, score_repair, stock,
)
from check_one_stock_file_on_minimal_missing_matchings import written_checker
from fixed_stock_file_for_matching_shore_degrees import build as shore_file
from one_permissive_pivot_file_for_minimal_missing_matchings import build as permutation_file
from recovering_known_row_degrees_in_a_protected_matching_file import build as labelled_file
from unlabelled_degree_histogram_in_one_matching_proof import build, histogram_conflicts


def row_masks(n, h):
    singles = [1 << j for j in range(n)]
    pairs = [a | b for a, b in combinations(singles, 2)]
    for choices in combinations(range(n), h):
        for rows in product(*(pairs if i in choices else singles for i in range(n))):
            yield sum(row << (n * i) for i, row in enumerate(rows))


def geometry(n, h):
    board = [[n * i + j for j in range(n)] for i in range(n)]
    return [sum(1 << j for j in row) for row in histogram_conflicts(board, h)]


def data_checks():
    decisions = forced = witnesses = 0
    for n in (2, 3, 4):
        all_cells = (1 << (n * n)) - 1
        for h in range(n + 1):
            lines = geometry(n, h)
            expected = (n * comb(n, 3) if h else 0)
            if h < n:
                expected += comb(n, h + 1) * comb(n, 2) ** (h + 1)
            assert len(set(lines)) == len(lines) == expected
            # Subsets of X plus one physical cell expose the unique minimal
            # forbidden core which can force that cell in a positive conflict.
            essential = set()
            for word in row_masks(n, h):
                outside = all_cells ^ word
                found = {}
                for conflict in lines:
                    nonzero = conflict & outside
                    assert nonzero
                    if nonzero.bit_count() == 1:
                        assert nonzero not in found
                        found[nonzero] = conflict
                assert sum(found) == outside
                essential.update(found.values())
                forced += len(found)
                decisions += 1
            assert essential == set(lines)
            witnesses += len(essential)
    print("Full histogram words, individually forced cells, necessary direct conflict cores:",
          decisions, forced, witnesses)


def permute_mask(mask, row, col):
    n = len(row)
    return sum(1 << (n * row[i] + col[j]) for i in range(n) for j in range(n)
               if mask >> (n * i + j) & 1)


def original(upstream, directory):
    assert sha256((upstream / "drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    n, h = 4, 2
    host, file, receipt = build(n, h)
    frozen = directory / "histogram.drat"
    file.dump(frozen)
    assert len(receipt.conflicts) == 880
    removed = [row for deletion, row in file.ops if deletion]
    assert len(removed) == receipt.body_deletions + receipt.prefix_deletions
    assert all(abs(lit) <= len(host.fields) for row in removed for lit in row)
    print("Frozen operations, public-body/prefix/switch/pad deletions and SHA-256:",
          len(file.ops), (receipt.body_deletions, receipt.prefix_deletions, 0, 0),
          sha256(frozen.read_bytes()).hexdigest(), flush=True)
    del file
    written = written_checker(upstream, directory)
    stock_bin = upstream / "drat-trim"
    portfolios = {"shore": (shore_file, n), "permutation": (permutation_file, n),
                  "cap2": (labelled_file, (2,) * n), "labelled": (labelled_file, (1, 2, 1, 2))}
    other_files = {}
    for key, (generator, arg) in portfolios.items():
        _, other, _ = generator(arg)
        other_files[key] = directory / (key + ".drat")
        other.dump(other_files[key])
        del other
    variables = len(host.fields) + 3 * len(host.permissions)
    clauses = len(host.clauses) + 8 * len(host.permissions)
    body = f"p cnf {variables} {clauses}\n".encode() + dimacs_rows(host.clauses)
    name = {z: (i, j) for i, row in enumerate(receipt.board) for j, z in enumerate(row)}
    order = tuple(range(n))
    renamings = [(order, order), ((1, 2, 3, 0), order), (order, (2, 0, 3, 1)),
                 ((2, 0, 3, 1), (1, 3, 0, 2))]
    for parent in (50225, 49505):
        for k, (rows, cols) in enumerate(renamings):
            mask = permute_mask(parent, rows, cols)
            matching = [p for p in permutations(order)
                        if all(mask >> (n * i + p[i]) & 1 for i in order)]
            assert len(matching) == int(parent == 50225)
            path = directory / "received.cnf"
            path.write_bytes(body + dimacs_rows(host.printed_permissions(co_graph(n, mask))))
            digest = sha256(path.read_bytes()).hexdigest()
            if not matching:
                assert score_repair(path, full_word(host, n, mask), expected_rows=clauses) == (digest, clauses)
            trace = directory / "received.trace"
            ok, report = stock(stock_bin, path, frozen, ("-f", "-I", "-r", str(trace)))
            assert ok == bool(matching), (parent, k, report[-12:])
            pivots = read_pivots(trace, receipt.conflicts)
            assert len(pivots) == len(receipt.conflicts)
            coordinates = [name[pivots[row]] for row in receipt.conflicts]
            assert all(not(mask >> (n * i + j) & 1) for i, j in coordinates)
            departures = sum(pivots[row] != row[0] for row in receipt.conflicts)
            assert departures == sum(mask >> (n * name[row[0]][0] + name[row[0]][1]) & 1
                                     for row in receipt.conflicts)
            written_ok, written_log = stock(written, path, frozen, ("-f", "-I"))
            assert not written_ok and departures
            compared = {}
            for key, prior in other_files.items():
                compared[key], _ = stock(stock_bin, path, prior, ("-f", "-I"))
            if matching and k in (0, 2):
                assert compared["labelled"]
            if not matching:
                assert not any(compared.values())
            pivot_hash = sha256(bytes(n * i + j for i, j in coordinates)).hexdigest()
            failed = [line.strip() for line in written_log if "RAT check on proof pivot failed" in line]
            assert failed
            print("source, relabel, mask, stock/written, departures, prior files, first written failure, "
                  "pivot digest and input SHA-256:", parent, k, mask, (ok, written_ok), departures,
                  compared, failed[0], pivot_hash, digest, flush=True)
    print("Original names/clauses per file; fully scored satisfiable files:", variables, clauses, 4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--physical-only", action="store_true")
    args = parser.parse_args()
    if not args.physical_only:
        data_checks()
    if args.upstream:
        with TemporaryDirectory(prefix="pnp-row-histogram-") as directory:
            original(args.upstream.resolve(), Path(directory))
