"""Compare a single indexed candidate with every word on two complete original files."""

from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

import numpy as np

from addressing_every_field_of_a_public_hall_candidate import CandidateBits
from check_a_single_stock_file_on_signed_path_projections import read_board
from check_one_degree_file_on_original_matching_supergraphs import co_graph, dimacs_rows
from check_original_hamming_votes_and_low_loss_on_five_lane_hall_inputs import all_cliques, write_body
from fixed_candidate_distances_on_succinct_hall_boards import (
    DistanceBoard, candidate_selection, distance_by_prefixes,
)
from random_access_five_lane_hall_words import word_size
from width_three_consequences_of_numbered_clique_panels import public_host


def score(path, fields, solutions):
    """Score all alternatives and retain exact failing positions and literals of the candidate."""
    failures = []
    digest = sha256()
    count = 0
    full = 2*solutions+1
    with path.open("rb") as stream:
        digest.update(stream.readline())
        while chunk := stream.readlines(1 << 20):
            block = b"".join(chunk)
            digest.update(block)
            ints = np.fromstring(block, dtype=np.int32, sep=" ").reshape(-1, 4)
            assert np.all(ints[:, 3] == 0)
            rows = ints[:, :3]
            values = fields[np.abs(rows)] ^ np.where(rows < 0, full, 0).astype(np.uint8)
            accepted = np.bitwise_or.reduce(values, axis=1)
            assert np.all((accepted & solutions) == solutions)
            for j in np.flatnonzero(accepted <= solutions):
                failures.append((count+int(j)+1, tuple(map(int, rows[j]))))
            count += len(rows)
    return count, failures, digest.hexdigest()


def audit(folder):
    side = 12
    size = word_size(side)
    host = public_host(2*side+2)
    body = folder/"body.cnf"
    clauses = write_body(body, host, side)
    start = body.stat().st_size
    original = DistanceBoard("", ((),), spare_pair=True, extra=2)
    oracle = CandidateBits(side, original.candidate_prefix)
    selection = candidate_selection(original)
    chosen = {i+1 for i, value in enumerate(selection) if value}
    public = bytearray(size+1)
    public[1:] = bytearray(oracle.bit(i) for i in range(1, size+1))
    lifted = host.lift(chosen)
    lifted.extend(bytes(3*len(host.permissions)))
    assert lifted == public
    print("All public candidate sites, selected vertices and word SHA-256", size, sorted(chosen),
          sha256(public[1:]).hexdigest(), flush=True)
    public_bits = np.frombuffer(public, dtype=np.uint8)
    common_failures = None
    for truth in (False, True):
        board = DistanceBoard("", () if truth else ((),), spare_pair=True, extra=2)
        assert board.side == side and selection == candidate_selection(board)
        tape = folder/"received.cnf"
        copyfile(body, tape)
        missing = sum(1 << (side*i+j) for i in range(side) for j in board.neighbors(i))
        with tape.open("ab") as out:
            out.write(dimacs_rows(host.printed_permissions(co_graph(side, missing))))
        raw = read_board(host, side, tape, start)
        assert raw == missing
        cliques = all_cliques(side, raw)
        assert len(cliques) == 2
        fields = public_bits << len(cliques)
        distances = []
        for j, clique in enumerate(cliques):
            selected = bytearray((clique >> v) & 1 for v in range(2*side+2))
            word = host.lift({v+1 for v, x in enumerate(selected) if x})
            word.extend(bytes(3*len(host.permissions)))
            values = np.frombuffer(word, dtype=np.uint8)
            fields |= values << j
            measured = int(np.count_nonzero(values != public_bits))
            assert measured == distance_by_prefixes(selection, selected)
            distances.append(measured)
        count, failures, tape_sha = score(tape, fields, (1 << len(cliques))-1)
        expected_bad_edges = {(board.s+1, side+board.successor(board.t)+1),
                              (board.t+1, side+board.successor(board.t)+1)}
        expected_bad_rows = {len(host.clauses)+8*idx+8
                             for idx, edge in enumerate(host.network.edges) if edge in expected_bad_edges}
        assert {i for i, _ in failures} == expected_bad_rows and len(failures) == 2
        assert count == clauses
        if common_failures is not None:
            assert failures == common_failures
        common_failures = failures
        assert sorted(distances) == ([329040, 421200] if truth else [209520, 324720])
        print("Truth, complete clauses, all legal distances, failed row IDs and literals, file SHA-256",
              truth, count, sorted(distances), failures, tape_sha, flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="candidate-hall-distance-") as tmp:
        audit(Path(tmp))
