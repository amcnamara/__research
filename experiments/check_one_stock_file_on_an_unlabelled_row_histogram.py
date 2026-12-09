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
from unlabelled_degree_histogram_in_one_matching_proof import build, build_for_groups, histogram_conflicts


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
            starts = [sum(line & -line == 1 << e for line in lines) for e in range(n * n)]
            weights = [int(h > 0) * comb(n-1-j, 2) + comb(n-1-i, h) * (n-1-j) * comb(n, 2)**h
                       for i in range(n) for j in range(n)]
            assert starts == weights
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


def block_checks():
    n = 4
    board = [[n*i + j for j in range(n)] for i in range(n)]
    menus = {}
    for a, b in product(range(3), repeat=2):
        lines = [sum(1 << e for e in row) for block, count in ((board[:2], a), (board[2:], b))
                 for row in histogram_conflicts(block, count)]
        menus[a, b] = lines
    assert [len(menus[a, 2-a]) for a in range(3)] == [20, 88, 20]
    words = 0
    for h in range(n + 1):
        for word in row_masks(n, h):
            a = (word & 255).bit_count() - 2
            outside = 65535 ^ word
            units = {line & outside for line in menus[a, h-a] if (line & outside).bit_count() == 1}
            assert sum(units) == outside
            words += 1
    print("Two-block inputs, count profiles, line counts at total two:", words, len(menus), [20, 88, 20])
    for side in range(3, 13):
        pairs = [(i, i+1) for i in range(0, side-1, 2)]
        if side % 2:
            pairs.append((side-1, 0))
        assert len(pairs) == (side+1)//2
        for single in range(side):
            # A pair is the only nonsingleton color class at h=n-1.
            assert any(single in pair for pair in pairs)


def original_block(upstream, directory, digit):
    assert sha256((upstream / "drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    groups = [(tuple(i for i in range(4) if (i >> digit) & 1 == bit), 1) for bit in (0, 1)]
    host, proof, receipt = build_for_groups(4, groups)
    assert len(receipt.conflicts) == 88
    frozen = directory / "one-double-per-block.drat"
    proof.dump(frozen)
    names = len(host.fields) + 3 * len(host.permissions)
    clauses = len(host.clauses) + 8 * len(host.permissions)
    body = f"p cnf {names} {clauses}\n".encode() + dimacs_rows(host.clauses)
    print("Block-file operations and SHA-256:", len(proof.ops), sha256(frozen.read_bytes()).hexdigest(),
          flush=True)
    for mask in (17180, 4698, 49505):
        path = directory / "received.cnf"
        path.write_bytes(body + dimacs_rows(host.printed_permissions(co_graph(4, mask))))
        ok, log = stock(upstream / "drat-trim", path, frozen, ("-f", "-I"))
        assert ok == (mask == (4698 if digit == 0 else 17180))
        if not ok and mask != 49505:
            denials = [[z for j, z in enumerate(row) if mask >> (4 * i + j) & 1]
                       for i, row in enumerate(receipt.board)]
            collision = {z for row in denials if len(row) == 2 for z in row}
            warnings = [line for line in log if "RAT check on proof pivot failed" in line]
            last = set(map(int, warnings[-1].partition("] ")[2].split()))
            assert last == collision | {0}
        print("Row-name digit, block profile (1,1), original mask, verified:", digit, mask, ok, flush=True)


def permute_mask(mask, row, col):
    n = len(row)
    return sum(1 << (n * row[i] + col[j]) for i in range(n) for j in range(n)
               if mask >> (n * i + j) & 1)


def original(upstream, directory, *, strict_comparison=False):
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
    cases = ((50225, True), (49505, False))
    if strict_comparison:
        cases = ((37516, True), (14476, False))
        renamings = [(order, order)]
    for parent, has_matching in cases:
        for k, (rows, cols) in enumerate(renamings):
            mask = permute_mask(parent, rows, cols)
            matching = [p for p in permutations(order)
                        if all(mask >> (n * i + p[i]) & 1 for i in order)]
            assert len(matching) == int(has_matching)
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
            if matching and not strict_comparison and k in (0, 2):
                assert compared["labelled"]
            if not matching or strict_comparison:
                assert not any(compared.values())
            pivot_hash = sha256(bytes(n * i + j for i, j in coordinates)).hexdigest()
            failed = [line.strip() for line in written_log if "RAT check on proof pivot failed" in line]
            assert failed
            print("source, relabel, mask, stock/written, departures, prior files, first written failure, "
                  "pivot digest and input SHA-256:", parent, k, mask, (ok, written_ok), departures,
                  compared, failed[0], pivot_hash, digest, flush=True)
    print("Original names/clauses per file; fully scored satisfiable files:", variables, clauses, len(renamings))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--physical-only", action="store_true")
    parser.add_argument("--block-control", action="store_true")
    parser.add_argument("--row-digit", choices=(0, 1), type=int, default=1)
    parser.add_argument("--strict-comparison", action="store_true")
    args = parser.parse_args()
    if not args.physical_only:
        data_checks()
        block_checks()
    if args.upstream:
        with TemporaryDirectory(prefix="pnp-row-histogram-") as directory:
            if args.block_control:
                original_block(args.upstream.resolve(), Path(directory), args.row_digit)
            else:
                original(args.upstream.resolve(), Path(directory), strict_comparison=args.strict_comparison)
