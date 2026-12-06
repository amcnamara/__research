"""Check the frozen DRAT file in both forward modes on original numbered CNFs."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_adaptive_rup_pools_on_numbered_matching_permissions import co_graph
from check_fixed_rup_on_original_numbered_half_clique_prints import stock
from check_the_last_opposing_row_in_fixed_numbered_rat_files import score_repair
from one_permissive_pivot_file_for_minimal_missing_matchings import build

STOCK_SOURCE = "d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee"
N8_PROOF = "ae4b0efd2a679e93da31956302c214fc9593e9fde681165257cc5ac8fb0de803"


def written_checker(upstream, directory):
    source = (upstream / "drat-trim.c").read_bytes()
    assert sha256(source).hexdigest() == STOCK_SOURCE
    search = b"    for (i = 0; i < size; i++) {\n      if (clause[i] == reslit) continue;"
    assert source.count(search) == 1
    patched = directory / "written.c"
    patched.write_bytes(source.replace(search, search.replace(b"i < size", b"i < 0")))
    checker = directory / "written-pivot"
    subprocess.run(["cc", str(patched), "-std=c99", "-O2", "-o", str(checker)], check=True)
    return checker


def dimacs_rows(rows):
    return "".join(f"{a} {b} {c} 0\n" for a, b, c in rows).encode("ascii")


def run(upstream, directory, jobs, all_signs):
    side = 3
    host, proof, common = build(side)
    output = directory / "all-minimal.drat"
    proof.dump(output)
    assert sha256(output.read_bytes()).hexdigest() == N8_PROOF
    assert (len(proof.ops), common) == (134432, 126030)
    written = written_checker(upstream, directory)
    conventional = upstream / "drat-trim"
    assert conventional.is_file()

    # Audit deletions on actual packet rows (including all W, both spellings and their identities).
    enabled = tuple(host.printed_permissions((1,) * len(host.permissions)))
    denied = tuple(host.printed_permissions((0,) * len(host.permissions)))
    removed = Counter(frozenset(row) for delete, row in proof.ops if delete)
    assert all(removed[frozenset(row)] == 0 for row in denied)
    enabled_deletions = sum(removed[frozenset(row)] for row in enabled)
    assert enabled_deletions == side**2
    assert all(removed[frozenset(row)] == 0 for j, row in enumerate(enabled) if j % 8 != 7)
    assert len({frozenset(row) for row in host.clauses}) == len(host.clauses)
    assert len(set(map(frozenset, enabled)) | set(map(frozenset, denied))) == 9 * len(host.permissions)
    print("operations, body prefix, fresh gates, deletions, enabled switches", len(proof.ops),
          common, dict(proof.gates), sum(removed.values()), enabled_deletions, flush=True)

    physical_count = len(host.clauses) + len(enabled)
    physical_vars = len(host.fields) + 3 * len(host.permissions)
    header = f"p cnf {physical_vars} {physical_count}\n".encode("ascii")
    body = header + dimacs_rows(host.clauses)
    minimal = {sum(1 << (side*i+j) for i, j in enumerate(p)) for p in permutations(range(side))}
    repairs = {mask ^ (1 << bit) for mask in minimal for bit in range(side**2) if mask >> bit & 1}
    assert len(minimal) == 6 and len(repairs) == 18
    witnesses = {}
    for i in range(side):
        word = host.lift({i + 1, *range(side + 1, 2 * side + 1)})
        word.extend(bytes(3 * len(host.permissions)))
        witnesses[i] = word

    def one(mask):
        graph = co_graph(side, mask)
        tail = dimacs_rows(host.printed_permissions(graph))
        path = directory / f"missing-{mask}.cnf"
        with path.open("wb") as dest:
            dest.write(body)
            dest.write(tail)
        digest = sha256(path.read_bytes()).hexdigest()
        checks = []
        for program in (conventional, written):
            accepted, log = stock(program, path, output, ("-f", "-I"))
            warnings = sum("RAT check on proof pivot failed" in line for line in log)
            absent = sum("does not occur" in line for line in log)
            assert absent == mask.bit_count(), (mask, absent, log[-10:])
            checks.append((accepted, warnings))
        if mask in minimal:
            assert checks == [(True, 6), (False, 1)], (mask, checks)
        assert (checks[0][0], checks[1][0]) == (mask in minimal, False), (mask, checks)
        literal_count = 0
        if mask in repairs:
            i, = (i for i in range(side) if (mask >> (side*i)) & ((1 << side)-1) == 0)
            assert score_repair(path, witnesses[i]) == (digest, physical_count)
            literal_count = physical_count
        path.unlink()
        return mask, digest, checks, literal_count

    redundant = {0x113, 0x1ff}
    assert all(any(p & mask == p for p in minimal) and mask not in minimal for mask in redundant)
    masks = sorted(range(1 << (side**2)) if all_signs else minimal | repairs | redundant)
    tally = Counter()
    bank = sha256()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for mask, digest, results, literal_count in pool.map(one, masks):
            bank.update(mask.to_bytes(2, "little") + bytes.fromhex(digest))
            statuses = tuple(value for value, warnings in results)
            tally[statuses] += 1
            tally["original positive rows"] += literal_count
            if mask in minimal | repairs | redundant:
                print("missing, input SHA-256, stock/written", mask, digest, results, flush=True)
    assert tally[True, False] == 6 and tally[False, False] == len(masks) - 6
    assert tally["original positive rows"] == 18 * physical_count
    print("numbered sign stream digest, outcomes, direct positive rows", bank.hexdigest(),
          dict(tally), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", required=True, type=Path,
                        help="pinned drat-trim source directory containing its stock executable")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--all-signs", action="store_true")
    parser.add_argument("--directory", type=Path)
    args = parser.parse_args()
    if args.directory:
        args.directory.mkdir(parents=True, exist_ok=True)
        run(args.upstream.resolve(), args.directory, args.jobs, args.all_signs)
    else:
        with TemporaryDirectory() as tmp:
            run(args.upstream.resolve(), Path(tmp), args.jobs, args.all_signs)
