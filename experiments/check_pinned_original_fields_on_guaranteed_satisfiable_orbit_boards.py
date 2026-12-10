"""Exhaust small Hall reports, score every lifted word, and refute wrong original pins."""

import argparse
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

from check_a_single_stock_file_on_signed_path_projections import (
    hall_vertices, header_body, read_board, vertex_positions,
)
from check_one_degree_file_on_original_matching_supergraphs import (
    STOCK_SOURCE, co_graph, dimacs_rows, score_repair, stock,
)
from forced_hall_bits_of_satisfiable_reversible_orbit_boards import source_board
from naming_hall_cliques_on_positive_cross_permissions import hall_clique
from one_permissive_pivot_file_for_minimal_missing_matchings import body_prefix


def zero_units(file, a):
    b, c = a+1, a+2
    for clause in ((-a, -b), (-a, b), (-a,), (a, -b), (-b,), (-c,)):
        file.add(*clause)


def first_panel_complements(file, host):
    # Physical positions for the six underlying variables in the first panel.
    sites = (1, 2, 3, 6, 9, 12)
    labels = {host.fields[v-1] for v in sites}
    assert len(labels) == 6
    ports = 18*len(host.port_rows)
    uses = defaultdict(list)
    for k, label in enumerate(host.fields[:ports], 1):
        uses[label].append(k)
    equal = ports+1
    guard0 = ports+1+3*sum(len(ps) >= 3 for ps in uses.values())
    guard = guard0
    pads = set()
    for label, ps in uses.items():
        if len(ps) >= 3:
            if label in labels:
                for u, v in combinations(range(equal, equal+3), 2):
                    file.add(-u, v)
                    file.add(u, -v)
            equal += 3
            length = len(ps)+3
        else:
            length = 2 if len(ps) == 2 else 0
        if label in labels:
            pads.update(guard0+3*((g-guard0)//3) for g in range(guard, guard+length))
        guard += length
    assert equal == guard0
    for a in sorted(pads):
        zero_units(file, a)
    # Inconsistent literal pairs on the first six-window exact-one ring.
    cases = tuple(v for v in sites if v not in (2, 9))
    file.split((2, 9), cases)
    file.split((-2, -9), cases)


def supplemental_proof(n):
    host, file, vertices, _, _, _ = body_prefix(n)
    assert vertices[0] == 2
    first_panel_complements(file, host)
    for j in range(len(host.permissions)):
        zero_units(file, len(host.fields)+3*j+1)
    file.split((), vertices)
    assert not any(delrow for delrow, _ in file.ops)
    return host, file


def clique_census(n, raw):
    solutions, tested = [], 0
    vertices = 2*n+2
    for k in range(n+1, vertices+1):
        for subset in combinations(range(vertices), k):
            tested += 1
            if subset[-1] >= 2*n:
                continue
            blocked = any(raw >> (i*n+j-n) & 1 for i in subset for j in subset if i < n <= j)
            if not blocked:
                assert k == n+1
                solutions.append(sum(1 << i for i in subset))
    return sorted(solutions), tested


def audit(upstream, folder, side):
    assert sha256((upstream/"drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    host, file = supplemental_proof(side)
    proof = folder/f"pin-{side}.drat"
    file.dump(proof)
    expected = {4: "f883abef007fd55d97537bcf716cba521dedebab5872b7e88f35953ad4d5f2b4",
                6: "795747be1d27c60dee3eae8b80d451b72b19e9bdca0684dacce6f6bd718dd445"}
    assert sha256(proof.read_bytes()).hexdigest() == expected[side]
    body, clauses = header_body(host)
    nvars = len(host.fields)+3*len(host.permissions)
    named = vertex_positions(host, 2*side+2)
    selector = hall_clique(side)
    print("Side, proof operations/digest, original names/clauses:", side, len(file.ops),
          sha256(proof.read_bytes()).hexdigest(), nvars, clauses, flush=True)
    for value in (False, True):
        board = source_board("", () if value else ((),), spare_pair=side == 6)
        assert board.side == side
        missing = sum(1 << (i*side+j) for i in range(side) for j in board.neighbors(i))
        path = folder/"original.cnf"
        suffix = dimacs_rows(host.printed_permissions(co_graph(side, missing)))
        path.write_bytes(body+suffix)
        raw = read_board(host, side, path, len(body))
        assert raw == missing
        cliques, visited = clique_census(side, raw)
        assert len(cliques) == (2 if side == 6 else 1)
        baseline = hall_vertices(selector, ((1 << (side*side))-1) ^ raw)
        assert sum(1 << i for i in baseline) in cliques
        digests = set()
        for mask in cliques:
            chosen = {i+1 for i in range(2*side) if mask >> i & 1}
            word = host.lift(chosen)
            word.extend(bytes(3*len(host.permissions)))
            assert set(i+1 for i, v in enumerate(named) if word[v]) == chosen
            assert (word[2], word[9]) == (value, not value)
            assert score_repair(path, word, expected_rows=clauses)[1] == clauses
            digests.add(sha256(bytes(word[1:])).hexdigest())
        assert len(digests) == len(cliques)
        print("Truth, received missing board, candidate Hall reports, all clique masks, "
              "public Hall choice, fields 2/9 and full word digests:", value, raw, visited,
              cliques, sorted(i+1 for i in baseline), (int(value), int(not value)), sorted(digests),
              flush=True)
        # Each run checks every possible completion of the remaining original named bits.
        # A single appended unit is only a diagnostic on the otherwise unchanged received tape.
        header, old_body = body.split(b'\n', 1)
        assert header == f"p cnf {nvars} {clauses}".encode("ascii")
        pinned = folder/"pinned.cnf"
        for site, required in ((2, value), (9, not value)):
            contradictory_literal = -site if required else site
            with pinned.open("wb") as stream:
                stream.write(f"p cnf {nvars} {clauses+1}\n".encode("ascii"))
                stream.write(old_body)
                stream.write(suffix)
                stream.write(f"{contradictory_literal} 0\n".encode("ascii"))
            verified, report = stock(upstream/"drat-trim", pinned, proof, ("-f", "-I", "-U"))
            assert verified, (contradictory_literal, report[-12:])
            print("Stock RUP-only refuted opposite original pin:", contradictory_literal, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--sides", type=int, nargs="+", choices=(4, 6), default=(4, 6))
    args = parser.parse_args()
    with TemporaryDirectory(prefix="forced-orbit-pin-") as folder:
        for n in args.sides:
            audit(args.upstream.resolve(), Path(folder), n)
