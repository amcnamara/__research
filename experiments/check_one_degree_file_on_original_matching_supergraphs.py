"""Test one unchanged stock proof on numbered hidden-order and mixed-degree inputs."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from check_adaptive_rup_pools_on_numbered_matching_permissions import co_graph
from check_fixed_rup_on_original_numbered_half_clique_prints import stock
from check_one_stock_file_on_minimal_missing_matchings import N8_PROOF, STOCK_SOURCE, dimacs_rows
from check_the_last_opposing_row_in_fixed_numbered_rat_files import score_repair
from fixed_permission_masks_on_numbered_matching_supergraphs import permutation_edges, triangular_missing
from fixed_stock_file_for_matching_shore_degrees import build, degree_tests
from one_permissive_pivot_file_for_minimal_missing_matchings import build as permutation_file


def degree_lists(n, z):
    cells = [(z >> (i*n)) & ((1 << n)-1) for i in range(n)]
    return (sorted((row.bit_count() for row in cells), reverse=True),
            sorted((sum((row >> j) & 1 for row in cells) for j in range(n)), reverse=True))


def blocker(n, r):
    return ((1 << (n*n))-1) ^ sum(1 << (i*n+j) for i in range(n-r+1) for j in range(r))


def logical_audit():
    summary = []
    comparisons = 0
    for n in range(2, 5):
        matchings = tuple(permutation_edges(p) for p in permutations(range(n)))
        deficient = [blocker(n, r) for r in range(1, n+1)]
        assert all(not any(z & p == p for p in matchings) for z in deficient)
        maximal = [degree_lists(n, z) for z in deficient]
        counts = Counter()
        for z in range(1 << (n*n)):
            steps = degree_tests(n, z)
            feasible = any(z & p == p for p in matchings)
            accepted = all(a or b for a, b in steps)
            counts[accepted, feasible] += 1
            assert not accepted or feasible
            degree = degree_lists(n, z)
            for r, (a, b) in enumerate(steps):
                dominated = all(x <= y for actual, limit in zip(degree, maximal[r])
                                for x, y in zip(actual, limit))
                assert dominated == (not a and not b)
                comparisons += 1
        summary.append((n, dict(counts)))
    return summary, comparisons


def full_word(host, side, missing):
    for vertices in combinations(range(2*side), side+1):
        blocked = any(missing & (1 << (i*side+j-side))
                      for i in vertices for j in vertices if i < side <= j)
        if not blocked:
            result = host.lift({i+1 for i in vertices})
            result.extend(bytes(3*len(host.permissions)))
            return result
    raise AssertionError("the positive control lacks a clique")


def physical_audit(upstream, directory, jobs):
    assert sha256((upstream/"drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    program = upstream/"drat-trim"
    native_host, prior, prior_prefix = permutation_file(3)
    parent_path = directory/"parent.drat"
    prior.dump(parent_path)
    assert sha256(parent_path.read_bytes()).hexdigest() == N8_PROOF
    del native_host
    host, file, common = build(3)
    assert common == prior_prefix and file.ops[:common] == prior.ops[:common]
    assert all(not deleted for deleted, row in file.ops)
    pd = directory/"degree.drat"
    file.dump(pd)
    degree_digest = sha256(pd.read_bytes()).hexdigest()
    assert degree_digest == "c4d1b1c59a2ff4ce677687f699fc221e67831d0c63c6251ca91ea255253943f9"
    n = 3
    perms = tuple(permutations(range(n)))
    mats = set(map(permutation_edges, perms))
    ferrers = {sum(1 << (n*a[i]+b[j]) for i in range(n) for j in range(i, n))
               for a in perms for b in perms}
    assert len(ferrers) == 36
    cycles = {511 ^ p for p in mats}
    exceptional = {z for z in range(512) if any(z & p == p for p in mats)
                   and not all(a or b for a, b in degree_tests(3, z))}
    assert len(exceptional) == 42 and mats <= exceptional
    mixed = {87}
    assert not any(all(v[j] for v in degree_tests(3, 87)) for j in range(2))
    assert all(any(v) for v in degree_tests(3, 87))
    positives = {z & ~(7 << (3*r)) for z, r in
                 [*((z, 0) for z in cycles), *((triangular_missing(p), 2) for p in perms)]}
    positives.update(blocker(n, r) for r in range(1, n+1))
    targets = sorted(ferrers | cycles | exceptional | mixed | positives)
    comparison = cycles | {triangular_missing(pi) for pi in perms} | {273, 275, 87} | positives
    sizes = len(host.fields)+3*len(host.permissions), len(host.clauses)+8*len(host.permissions)
    header = f"p cnf {sizes[0]} {sizes[1]}\n".encode("ascii")
    body = header+dimacs_rows(host.clauses)

    def run(z):
        path = directory/f"input-{z}.cnf"
        path.write_bytes(body+dimacs_rows(host.printed_permissions(co_graph(n, z))))
        digest = sha256(path.read_bytes()).hexdigest()
        physical = 0
        if z in positives:
            assert score_repair(path, full_word(host, n, z)) == (digest, sizes[1])
            physical = sizes[1]
        ok, report = stock(program, path, pd, ("-f", "-I"))
        if z not in exceptional:
            assert ok == (z not in positives), (z, report[-15:])
        warnings = sum("RAT check on proof pivot failed" in line for line in report)
        if z in comparison:
            parent_ok, parent_log = stock(program, path, parent_path, ("-f", "-I"))
            assert parent_ok == (z in mats), (z, parent_log[-15:])
        path.unlink()
        return z, ok, warnings, physical, digest

    results = {}
    alternate = Counter()
    words = 0
    input_digest = sha256()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for z, ok, warnings, physical, digest in pool.map(run, targets):
            results[z] = ok
            alternate[ok, warnings] += 1
            words += physical
            input_digest.update(z.to_bytes(2, "little")+bytes.fromhex(digest))
    assert all(results[z] for z in ferrers | cycles | mixed)
    assert results[275] and not results[273]
    accepted_extra = sorted(z for z in exceptional-mats if results[z])
    rejected_extra = sorted(z for z in exceptional-mats if not results[z])
    assert not any(results[z] for z in mats)
    assert len(accepted_extra) == 36 and not rejected_extra
    print("original sizes, prefix, gates, operations and proof SHA-256",
          sizes, common, dict(file.gates), len(file.ops), degree_digest)
    print("hidden Ferrers, six-cycles, exceptional permutations accepted, nonminimal exception success/failure",
          len(ferrers), len(cycles), sum(results[z] for z in mats), accepted_extra, rejected_extra)
    print("degree/parent verifications, positive words/clauses, alternative pivot warnings",
          len(targets), len(comparison), len(positives), words, dict(alternate))
    print("ordered received input digest", input_digest.hexdigest())


def side_four_boundary(upstream, directory):
    """The diagonal plus one extra edge is a nonminimal negative on ten vertices."""
    assert sha256((upstream/"drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    host, proof, prefix = build(4)
    output = directory/"degree-four.drat"
    proof.dump(output)
    assert sha256(output.read_bytes()).hexdigest() == "afc6b3e0004b7ae4c9901ec3d285758682d0294a07f8d9b05909762f75cf53b5"
    diagonal = permutation_edges(range(4))
    missing = diagonal | 2
    assert missing.bit_count() == 5 and not all(any(step) for step in degree_tests(4, missing))
    variables = len(host.fields)+3*len(host.permissions)
    clauses = len(host.clauses)+8*len(host.permissions)
    path = directory/"one-extra.cnf"
    with path.open("wb") as out:
        out.write(f"p cnf {variables} {clauses}\n".encode("ascii"))
        out.write(dimacs_rows(host.clauses))
        out.write(dimacs_rows(host.printed_permissions(co_graph(4, missing))))
    assert sha256(path.read_bytes()).hexdigest() == "c52454150bbf34b734eb67c2291c880501049d5a73ff713c313404524658383c"
    ok, report = stock(upstream/"drat-trim", path, output, ("-f", "-I"))
    assert not ok, report[-12:]
    print("nonminimal side-four failure, variables, clauses, prefix and proof operations",
          missing, variables, clauses, prefix, len(proof.ops))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--side-four-boundary", action="store_true")
    options = parser.parse_args()
    if options.side_four_boundary:
        if options.upstream is None:
            parser.error("--side-four-boundary requires --upstream")
        with TemporaryDirectory(prefix="side-four-stock-") as directory:
            side_four_boundary(options.upstream.resolve(), Path(directory))
    else:
        print("all logical controls, sorted-degree dominance comparisons", logical_audit(), flush=True)
    if options.upstream and not options.side_four_boundary:
        with TemporaryDirectory(prefix="fixed-degree-stock-") as directory:
            physical_audit(options.upstream.resolve(), Path(directory), options.jobs)
