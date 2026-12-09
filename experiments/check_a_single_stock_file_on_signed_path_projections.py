"""Score one protected proof and pull physical witnesses through the signed path layout."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from check_actual_pivots_in_known_degree_matching_files import read_pivots
from check_first_negation_on_total_bipartite_matching import rank_by_augmentation
from check_one_degree_file_on_original_matching_supergraphs import (
    STOCK_SOURCE, co_graph, dimacs_rows, full_word, score_repair, stock,
)
from check_one_stock_file_on_minimal_missing_matchings import written_checker
from kleene_matching_on_partial_permissions import augmenting_matcher
from naming_hall_cliques_on_positive_cross_permissions import hall_clique
from pinned_gate_sign_cnf import zero_pad_rows
from recovering_known_row_degrees_in_a_protected_matching_file import build
from signed_path_projection_into_known_matching_degrees import path_projection


def header_body(host):
    variables = len(host.fields)+3*len(host.permissions)
    clauses = len(host.clauses)+8*len(host.permissions)
    return f"p cnf {variables} {clauses}\n".encode("ascii")+dimacs_rows(host.clauses), clauses


def read_board(host, n, path, suffix):
    """Read every private pad and switch in the received numbered suffix."""
    positions = {pair: k for k, pair in enumerate(combinations(range(2*n+2), 2))}
    bits = []
    with path.open("rb") as stream:
        stream.seek(suffix)
        for j, product in enumerate(host.permissions):
            a = len(host.fields)+3*j+1
            for pad in zero_pad_rows((a, a+1, a+2)):
                assert tuple(map(int, stream.readline().split())) == (*pad, 0)
            p, sign, b, zero = map(int, stream.readline().split())
            assert (p, abs(sign), b, zero) == (-product, a, a+1, 0)
            bits.append(sign > 0)
        assert not stream.read(1)
    z = sum(int(bits[positions[i, n+j]]) << (i*n+j) for i in range(n) for j in range(n))
    assert tuple(not b for b in bits) == tuple(map(bool, co_graph(n, z)))
    return z


def vertex_positions(host, vertices):
    named = {}
    for site, field in enumerate(host.fields, 1):
        if 0 < field < len(host.slot_labels):
            source = host.slot_labels[field]
            if 1 <= source <= vertices:
                named.setdefault(source, site)
    assert len(named) == vertices
    return tuple(named[i+1] for i in range(vertices))


def hall_vertices(program, allowed):
    m = len(program.vertices)//2
    values = program.circuit.evaluate([(allowed >> i) & 1 for i in range(m*m)], 1)
    return {i for i, (wire, _) in enumerate(program.vertices) if values[wire]}


def path_control():
    cases = 0
    for n in range(2, 17):
        for left in range(1 << n):
            forbidden = (left | left >> 1) & ((1 << (n-1))-1)
            size = left.bit_count()+(n-1)-forbidden.bit_count()
            assert size <= n-1+(left == (1 << n)-1)
            cases += 1
    lifts = 0
    for n in range(2, 8):
        projection = path_projection(n)
        assert projection.size == n*n+1
        assert sum(0 < abs(c) < n*n+1 for c in projection.cells) == 2*n*n
        assert sum(c == n*n+1 for c in projection.cells) == 2*n*(n-1)+1
        for matching in permutations(range(n)):
            old = sum(1 << (i*n+j) for i, j in enumerate(matching))
            image = projection.image(old)
            lifted = projection.lift_matching(matching)
            assert projection.pull_matching(lifted) == matching
            assert all(image & (1 << (i*projection.size+j)) for i, j in enumerate(lifted))
            lifts += 1
    ranks = 0
    for n in (2, 3, 4):
        projection = path_projection(n)
        for z in range(1 << (n*n)):
            target = projection.image(z)
            assert rank_by_augmentation(projection.size, target) == (
                projection.size-n+rank_by_augmentation(n, z))
            ranks += 1
    return cases, lifts, ranks


def physical(upstream, directory, jobs, masks):
    projection = path_projection(2)
    results = physical_projection(
        upstream, directory, jobs, masks, projection, build(projection.degrees),
        projection.degrees, (50, 100, 5),
        "73bee504aa4d9a4e07b07fa017ecf602e8a4540dc0d05cb97f893e8df3a6bff5",
    )
    for source, target, _, _, _, departures, *_ in results:
        actual = sum(comb(projection.size-j-1, k)
                     for i, k in enumerate(projection.degrees) for j in range(projection.size)
                     if (target >> (i*projection.size+j)) & 1)
        assert departures == actual == 2+6*(source & 5).bit_count()+3*(source & 10).bit_count()
    return results


def physical_projection(upstream, directory, jobs, masks, projection, proof_data,
                        family, counts, expected_hash, target_baseline=None):
    assert sha256((upstream/"drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    source_n = projection.n
    m = projection.size
    host, file, receipt = proof_data
    target_proof = directory/"projected.drat"
    file.dump(target_proof)
    file_hash = sha256(target_proof.read_bytes()).hexdigest()
    assert file_hash == expected_hash
    conflicts, body_deletions, inversions = counts
    assert len(receipt.conflicts) == conflicts
    assert (receipt.body_deletions, receipt.prefix_deletions) == (body_deletions, 0)
    small, earlier, _ = build((1, 1))
    prior_proof = directory/"raw-known-one.drat"
    earlier.dump(prior_proof)
    if target_baseline is not None:
        prior_target = directory/"target-known-degree.drat"
        build(target_baseline)[1].dump(prior_target)
    source_body, source_rows = header_body(small)
    target_body, target_rows = header_body(host)
    named = vertex_positions(host, 2*m+2)
    circuit, outputs = augmenting_matcher(m, return_witness=True)
    hall = hall_clique(m)
    assert len(hall.circuit.inversions) == inversions
    strict = written_checker(upstream, directory)
    print("received sides, exposure, one file, operations, body/prefix/switch/pad deletions",
          source_n, m, family, file_hash, len(file.ops), (body_deletions, 0, 0, 0), flush=True)

    def one(z):
        source = directory/f"source-{z}.cnf"
        target = directory/f"target-{z}.cnf"
        source.write_bytes(source_body+dimacs_rows(small.printed_permissions(co_graph(source_n, z))))
        raw = read_board(small, source_n, source, len(source_body))
        image = projection.image(raw)
        target.write_bytes(target_body+dimacs_rows(host.printed_permissions(co_graph(m, image))))
        received = read_board(host, m, target, len(target_body))
        assert raw == z and received == image
        coordinate = {e: i*m+j for i, row in enumerate(receipt.board) for j, e in enumerate(row)}
        denied = {e for e, idx in coordinate.items() if (received >> idx) & 1}
        enabled = set()
        for clause in receipt.conflicts:
            options = set(clause)-denied
            assert options
            if len(options) == 1:
                enabled.update(options)
        assert enabled == set(coordinate)-denied
        values = circuit.evaluate([int(e not in enabled) for row in receipt.board for e in row], 1)
        matched = [values[i] for i in outputs]
        negative = sum(matched) == m
        selected = hall_vertices(hall, ((1 << (m*m))-1) ^ received)
        assert len(selected) == (0 if negative else m+1)
        assert negative == any(all(z >> (source_n*i+j) & 1 for i, j in enumerate(p))
                               for p in permutations(range(source_n)))
        trace = directory/f"pivots-{z}.txt"
        ok, _ = stock(upstream/"drat-trim", target, target_proof, ("-f", "-I", "-r", str(trace)))
        pivots = read_pivots(trace, receipt.conflicts)
        assert set(pivots) == set(receipt.conflicts)
        assert all(e in enabled for e in pivots.values())
        departures = sum(pivots[row] != row[0] for row in receipt.conflicts)
        written_ok, _ = stock(strict, target, target_proof, ("-f", "-I"))
        assert ok == negative and written_ok == (negative and not departures)
        prior_ok, _ = stock(upstream/"drat-trim", source, prior_proof, ("-f", "-I"))
        baseline_ok = None
        if target_baseline is not None:
            baseline_ok, _ = stock(upstream/"drat-trim", target, prior_target, ("-f", "-I"))
        measured = 0
        if negative:
            order = tuple(next(j for j in range(m) if matched[i*m+j]) for i in range(m))
            witness = projection.pull_matching(order)
            assert all((raw >> (source_n*i+j)) & 1 for i, j in enumerate(witness))
        else:
            original_enum = full_word(host, m, received)
            enum_sites = {i for i, where in enumerate(named) if original_enum[where]}
            projection.pull_clique({i for i in enum_sites if i < m},
                                  {i-m for i in enum_sites if m <= i < 2*m})
            word = host.lift({i+1 for i in selected})
            word.extend(bytes(3*len(host.permissions)))
            assert score_repair(target, word, expected_rows=target_rows)[1] == target_rows
            vertices = {i for i, where in enumerate(named) if word[where]}
            assert vertices == selected
            left, right = projection.pull_clique({i for i in vertices if i < m},
                                                {i-m for i in vertices if m <= i < 2*m})
            assert not any(raw >> (source_n*i+j) & 1 for i in left for j in right)
            witness = tuple(sorted([*(i+1 for i in left), *(source_n+j+1 for j in right)])[:source_n+1])
            old_word = small.lift(set(witness))
            old_word.extend(bytes(3*len(small.permissions)))
            assert score_repair(source, old_word, expected_rows=source_rows)[1] == source_rows
            measured = target_rows+source_rows
        identity = sha256(target.read_bytes()).hexdigest()
        for path in (source, target, trace):
            path.unlink()
        return z, received, ok, written_ok, prior_ok, departures, witness, measured, identity, baseline_ok

    results = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for result in pool.map(one, masks):
            results.append(result)
            print("source, target, stock, written, prior raw, departures, source witness, scored rows, digest, prior target",
                  *result, flush=True)
    if len(results) == 16:
        assert sum(r[2] for r in results) == 7
        assert sum(r[7] for r in results) == 9*(source_rows+target_rows)
    print("total inputs, stock/written/raw prior accepts, literal clauses",
          len(results), *(sum(r[k] for r in results) for k in (2, 3, 4, 7)), flush=True)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--masks", type=int, nargs="+")
    cmd = parser.parse_args()
    print("path independent sets, named lifts and exact source/target matching ranks", path_control(), flush=True)
    if cmd.upstream:
        masks = cmd.masks or [0, 9, 6, *(x for x in range(16) if x not in (0, 9, 6))]
        with TemporaryDirectory(prefix="signed-stock-path-") as folder:
            physical(cmd.upstream.resolve(), Path(folder), cmd.jobs, masks)
