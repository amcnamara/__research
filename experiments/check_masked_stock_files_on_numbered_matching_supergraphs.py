"""Replay fixed-mask forward DRAT files on unmodified eight-vertex DIMACS inputs."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from check_adaptive_rup_pools_on_numbered_matching_permissions import co_graph
from check_fixed_rup_on_original_numbered_half_clique_prints import stock
from check_one_stock_file_on_minimal_missing_matchings import N8_PROOF, STOCK_SOURCE, dimacs_rows
from check_the_last_opposing_row_in_fixed_numbered_rat_files import score_repair
from fixed_permission_masks_on_numbered_matching_supergraphs import (
    masked_file, permutation_edges, triangular_missing,
)
from one_permissive_pivot_file_for_minimal_missing_matchings import build


def run(upstream, directory, jobs):
    assert sha256((upstream/"drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    program = upstream/"drat-trim"
    assert program.is_file()
    side = 3
    perms = tuple(permutations(range(side)))
    matchings = tuple(map(permutation_edges, perms))
    full = (1 << (side*side))-1
    host, base, _ = build(side)
    base_path = directory/"parent.drat"
    base.dump(base_path)
    frozen = base_path.read_bytes()
    assert sha256(frozen).hexdigest() == N8_PROOF
    enabled = tuple(host.printed_permissions((1,)*len(host.permissions)))
    denied = tuple(host.printed_permissions((0,)*len(host.permissions)))
    pads = [frozenset(row) for i, row in enumerate(enabled) if i % 8 != 7]
    assert len(pads) == len(set(pads)) == 7*len(host.permissions)

    files = {full: base_path}
    file_digest = sha256()
    for keep in matchings:
        proof, extra = masked_file(host, base, side, keep)
        removed = Counter(frozenset(row) for delete, row in proof.ops if delete)
        assert all(not removed[pad] for pad in pads)
        added_denials = set(extra) & set(denied[7::8])
        assert len(added_denials) == side*side-side
        assert all(removed[frozenset(row)] == int(row in added_denials) for row in denied[7::8])
        path = directory/f"keep-{keep}.drat"
        proof.dump(path)
        data = path.read_bytes()
        assert data.endswith(frozen) and len(proof.ops) == 134444
        file_digest.update(keep.to_bytes(2, "little") + sha256(data).digest())
        files[keep] = path

    counts = len(host.clauses)+len(enabled)
    names = len(host.fields)+3*len(host.permissions)
    assert (names, counts) == (283764, 728336)
    body = f"p cnf {names} {counts}\n".encode("ascii")+dimacs_rows(host.clauses)
    rows = {}
    repairs = {}
    tests = {}
    for i, pi in enumerate(perms):
        for z, empty_row in ((full ^ matchings[i], 0), (triangular_missing(pi), side-1)):
            tests[z] = tuple(files)
            occupied = z & (((1 << side)-1) << (side*empty_row))
            repaired = z ^ occupied
            repairs[repaired] = empty_row
            # Keep the frozen checker and one file actually accepting its parent.
            active = next(p for p in matchings if z & p == p)
            tests[repaired] = tuple(sorted(set(tests.get(repaired, ())) | {full, active}))
    for r in set(repairs.values()):
        word = host.lift({r+1, *range(side+1, 2*side+1)})
        word.extend(bytes(3*len(host.permissions)))
        rows[r] = word

    def check(z):
        cnf = directory/f"missing-{z}.cnf"
        tail = dimacs_rows(host.printed_permissions(co_graph(side, z)))
        cnf.write_bytes(body+tail)
        digest = sha256(cnf.read_bytes()).hexdigest()
        physical = 0
        if z in repairs:
            assert score_repair(cnf, rows[repairs[z]]) == (digest, counts)
            physical = counts
        caught = []
        for keep in tests[z]:
            accepted, report = stock(program, cnf, files[keep], ("-f", "-I"))
            expected = (z & keep) in matchings
            assert accepted == expected, (z, keep, report[-12:])
            if accepted:
                caught.append(keep)
        cnf.unlink()
        return z, digest, caught, physical

    received = sha256()
    decisions = accepted = scored = 0
    covered = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for z, digest, caught, physical in pool.map(check, sorted(tests)):
            received.update(z.to_bytes(2, "little")+bytes.fromhex(digest))
            decisions += len(tests[z])
            accepted += len(caught)
            scored += physical
            covered[z] = set(caught)
    assert all(full not in choices for choices in covered.values())
    assert all(len(covered[full ^ p]) == 2 for p in matchings)
    assert all(covered[triangular_missing(pi)] == {p} for pi, p in zip(perms, matchings))
    assert all(not covered[z] for z in repairs)
    assert all(covered[full ^ p] & {84, 98, 140, 161} for p in matchings)
    print("original variables/clauses, seven-row pads and fixed proof operations",
          names, counts, len(pads), len(base.ops), len(base.ops)+2*(side*side-side))
    print("source files, actual stock decisions, accepted, distinct SAT repairs and clauses scored",
          len(tests), decisions, accepted, len(repairs), scored)
    print("ordered received input / masked proof SHA-256", received.hexdigest(), file_digest.hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", required=True, type=Path,
                        help="pinned drat-trim checkout containing its stock executable")
    parser.add_argument("--jobs", type=int, default=2)
    opts = parser.parse_args()
    with TemporaryDirectory(prefix="fixed-mask-stock-") as directory:
        run(opts.upstream.resolve(), Path(directory), opts.jobs)
