"""Check four succinct clock descriptions on original full protected matching tapes."""

import argparse
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from check_a_single_stock_file_on_signed_path_projections import (
    hall_vertices, header_body, read_board, vertex_positions,
)
from check_one_degree_file_on_original_matching_supergraphs import (
    STOCK_SOURCE, co_graph, dimacs_rows, score_repair, stock,
)
from naming_hall_cliques_on_positive_cross_permissions import hall_clique
from succinct_reversible_orbits_in_a_fixed_matching_proof import ClockPermutation, Gate
from unlabelled_degree_histogram_in_one_matching_proof import build


def audit(upstream, folder):
    assert sha256((upstream/"drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    n = 4
    host, file, receipt = build(n, n)
    proof = folder/"two-per-row.drat"
    file.dump(proof)
    proof_digest = sha256(proof.read_bytes()).hexdigest()
    assert proof_digest == "44a5ef83dd9402dfbbbcd388326256ecd9476048ddaf76b13539116f26837223"
    body, rows = header_body(host)
    sizes = (len(host.fields)+3*len(host.permissions), rows)
    print("Fixed proof, ops, positive triples, body deletions, prefix deletions, "
          "variables and clauses:", proof_digest, len(file.ops), len(receipt.conflicts),
          receipt.body_deletions, receipt.prefix_deletions, sizes, flush=True)
    names = vertex_positions(host, 2*n+2)
    hall = hall_clique(n)
    for selector in range(4):
        machine = ClockPermutation(1, 1, lambda j: Gate(0) if selector >> j & 1 else None)
        graph = sum(1 << (i*n+j) for i in range(n) for j in range(n) if machine.missing(i, j))
        path = folder/f"clock-{selector}.cnf"
        path.write_bytes(body+dimacs_rows(host.printed_permissions(co_graph(n, graph))))
        raw = read_board(host, n, path, len(body))
        assert raw == (42410, 42342, 38570, 38502)[selector]
        assert raw == graph and all(((raw >> (n*i)) & 15).bit_count() == 2 for i in range(n))
        matching = next((p for p in permutations(range(n))
                         if all(raw >> (n*i+j) & 1 for i, j in enumerate(p))), None)
        accepted, _ = stock(upstream/"drat-trim", path, proof, ("-f", "-I"))
        assert accepted == bool(selector.bit_count() % 2) == (matching is not None)
        allowed = ((1 << (n*n))-1) ^ raw
        vertices = hall_vertices(hall, allowed)
        assert len(vertices) == (0 if accepted else n+1)
        word_digest = None
        tape_digest = sha256(path.read_bytes()).hexdigest()
        if vertices:
            word = host.lift({i+1 for i in vertices})
            word.extend(bytes(3*len(host.permissions)))
            assert {i for i, marker in enumerate(names) if word[marker]} == vertices
            assert score_repair(path, word, expected_rows=rows) == (tape_digest, rows)
            word_digest = sha256(bytes(word[1:])).hexdigest()
        print("Clock-selector, received board, stock, matching, Hall vertices (1-based), "
              "native input/word digests:", selector, raw, accepted, matching,
              sorted(i+1 for i in vertices), tape_digest, word_digest, flush=True)
        path.unlink()
    assert sha256(proof.read_bytes()).hexdigest() == proof_digest


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path, required=True)
    options = parser.parse_args()
    with TemporaryDirectory(prefix="orbit-stock-") as folder:
        audit(options.upstream.resolve(), Path(folder))
