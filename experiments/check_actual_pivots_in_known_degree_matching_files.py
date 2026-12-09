"""Compare the signed stock pivot trace, exact row exposure and literal SAT repairs."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from check_one_degree_file_on_original_matching_supergraphs import (
    STOCK_SOURCE, co_graph, degree_tests, dimacs_rows, full_word, score_repair, stock,
)
from check_one_stock_file_on_minimal_missing_matchings import written_checker
from fixed_stock_file_for_matching_shore_degrees import build as comparison_file
from kleene_matching_on_partial_permissions import augmenting_matcher
from recovering_known_row_degrees_in_a_protected_matching_file import build


def local_rows():
    tests = 0
    for n in range(2, 10):
        for cap in range(n+1):
            conflicts = [sum(1 << e for e in c) for c in combinations(range(n), cap+1)]
            for z in range(1 << n):
                if z.bit_count() > cap:
                    assert any(c & ~z == 0 for c in conflicts)
                    continue
                forced = 0
                for c in conflicts:
                    enabled = c & ~z
                    assert enabled
                    if enabled.bit_count() == 1:
                        forced |= enabled
                    tests += 1
                assert forced == ((1 << n)-1-z if z.bit_count() == cap else 0)
    return tests


def named_output():
    counts = []
    for n in (2, 3, 4):
        size = 1 << (n*n)
        universe = (1 << size)-1
        available = []
        for j in range(n*n):
            block = 1 << j
            available.append(universe // ((1 << (2*block))-1) * (((1 << block)-1) << block))
        circuit, outputs = augmenting_matcher(n, return_witness=True)
        values = circuit.evaluate(available, universe)
        chosen = [values[j] for j in outputs]
        assert all(p & ~a == 0 for p, a in zip(chosen, available, strict=True))
        for i in range(n):
            for group in (chosen[i*n:(i+1)*n], chosen[i::n]):
                assert all(a & b == 0 for a, b in combinations(group, 2))
        expected = actual = 0
        for order in permutations(range(n)):
            can = used = universe
            for i, j in enumerate(order):
                can &= available[i*n+j]
                used &= chosen[i*n+j]
            expected |= can
            actual |= used
        assert actual == expected
        counts.append((n, size, actual.bit_count()))
    return counts


def read_pivots(path, conflicts):
    """The unmodified stock -r trace places the verified resolution pivot first."""
    wanted = {frozenset(row): row for row in conflicts}
    names = {str(e) for row in conflicts for e in row}
    found = {}
    with path.open() as lines:
        for line in lines:
            front = line.partition(" 0 ")[0].split()
            if len(front) < 2 or front[1] not in names:
                continue
            lits = tuple(map(int, front[1:]))
            row = wanted.get(frozenset(lits))
            if row is not None:
                assert row not in found
                found[row] = lits[0]
    return found


def audit(upstream, directory, fixture, compare):
    assert sha256((upstream/"drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    if fixture == "cycle5":
        degrees = (2,)*5
        cases = [(18624707, True)]
    elif fixture == "extra4":
        degrees = (2, 1, 1, 1)
        cases = [(33827, True), (33827 ^ (1 << 15), False)]
    else:
        degrees = (2, 2, 2)
        # 347 has a forced last-column edge, 91 deletes it. 73 and 219
        # are comparable SAT signs under the same row-degree ceiling.
        cases = [(371, True), (347, True), (91, False), (219, False), (73, False)]
    n = len(degrees)
    host, proof, receipt = build(degrees)
    deletions = [row for deleted, row in proof.ops if deleted]
    assert len(deletions) == receipt.body_deletions+receipt.prefix_deletions
    assert all(all(abs(v) <= len(host.fields) for v in row) for row in deletions)
    assert len(receipt.conflicts) == sum(comb(n, k+1) for k in degrees)
    output = directory/"file.drat"
    proof.dump(output)
    digest = sha256(output.read_bytes()).hexdigest()
    if fixture == "small":
        assert digest == "2c9f3d2a8a8392fa2f7f612383ab10d410cf38a2540ab3cc6ba1c3c293bf8b04"
    if fixture == "cycle5":
        assert digest == "8fb70e4d92ecc17c6b46a8110e8521b743f62b83238a363910c0c8503e96a202"
    print("degrees, proof operations, public-body/prefix/switch/pad deletions, SHA-256",
          degrees, len(proof.ops), (receipt.body_deletions, receipt.prefix_deletions, 0, 0),
          digest, flush=True)
    variables = len(host.fields)+3*len(host.permissions)
    clauses = len(host.clauses)+8*len(host.permissions)
    body = f"p cnf {variables} {clauses}\n".encode("ascii")+dimacs_rows(host.clauses)
    coordinate = {e: (i, j) for i, row in enumerate(receipt.board) for j, e in enumerate(row)}
    written = written_checker(upstream, directory)
    if fixture == "small":
        cross = set(coordinate)
        guards = {f"{z} {-len(host.fields)-3*j-1} 0\n"
                  for j, z in enumerate(host.permissions) if z in cross}
        lines = output.read_text().splitlines(keepends=True)
        assert sum(line in guards for line in lines) == n*n
        bare = directory/"without-product-guards.drat"
        bare.write_text("".join(line for line in lines if line not in guards))
    prior_path = directory/"prior.drat"
    if compare:
        _, prior, _ = comparison_file(n)
        prior.dump(prior_path)
        del prior
    for z, negative in cases:
        path = directory/"input.cnf"
        path.write_bytes(body+dimacs_rows(host.printed_permissions(co_graph(n, z))))
        source = sha256(path.read_bytes()).hexdigest()
        if not negative:
            assert score_repair(path, full_word(host, n, z), expected_rows=clauses) == (source, clauses)
        if fixture == "small" and z in (73, 219):
            common = host.lift({1, 2, 3, 6})
            common.extend(bytes(3*len(host.permissions)))
            assert score_repair(path, common) == (source, clauses)
        if fixture == "small" and z == 371:
            bare_ok, bare_report = stock(upstream/"drat-trim", path, bare, ("-f", "-I"))
            assert not bare_ok
            assert any("654 978 1302 0" in line for line in bare_report)
        trace = directory/"actual.trace"
        ok, log = stock(upstream/"drat-trim", path, output, ("-f", "-I", "-r", str(trace)))
        assert ok == negative, (z, log[-15:])
        pivots = read_pivots(trace, receipt.conflicts)
        assert set(pivots) == set(receipt.conflicts), (z, len(pivots))
        selected = [pivots[row] for row in receipt.conflicts]
        for e in selected:
            i, j = coordinate[e]
            assert not z & (1 << (n*i+j))
        departures = sum(row[0] != pivots[row] for row in receipt.conflicts)
        first_misses = sum((z >> (n*coordinate[row[0]][0]+coordinate[row[0]][1])) & 1
                           for row in receipt.conflicts)
        assert departures == first_misses
        warnings = Counter()
        by_scope = set(map(frozenset, receipt.conflicts))
        for line in log:
            if "RAT check on proof pivot failed" in line:
                terms = line.split("] ", 1)[1].split()[:-1]
                warnings[frozenset(map(int, terms)) in by_scope] += 1
        assert warnings[True] == departures
        strict_ok, _ = stock(written, path, output, ("-f", "-I"))
        assert strict_ok == (negative and departures == 0)
        if compare:
            prior_ok, _ = stock(upstream/"drat-trim", path, prior_path, ("-f", "-I"))
            if fixture in ("cycle5", "extra4") or not negative:
                assert not prior_ok
            if all(any(pair) for pair in degree_tests(n, z)):
                assert prior_ok
        columns = "".join(str(coordinate[e][1]) for e in selected)
        if fixture == "cycle5":
            assert departures == 20
            assert columns == "23422322320000003433000000111400000011121112231112"
        if fixture == "extra4" and negative:
            assert departures == 7 and columns == "2322000232000113000112"
        print("mask, accepted, written-only, fallback count, actual named pivots, columns, original clauses, input SHA-256",
              z, ok, strict_ok, departures, selected, columns, clauses, source, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--fixture", choices=("small", "extra4", "cycle5"), default="small")
    parser.add_argument("--compare-degree-file", action="store_true")
    args = parser.parse_args()
    print("bounded row conflict checks, complete named circuit outputs", local_rows(), named_output(), flush=True)
    if args.upstream:
        with TemporaryDirectory(prefix="actual-known-degree-") as directory:
            audit(args.upstream.resolve(), Path(directory), args.fixture, args.compare_degree_file)
