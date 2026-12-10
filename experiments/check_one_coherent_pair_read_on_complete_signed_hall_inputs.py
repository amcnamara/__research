"""Decode the distance verdict with one exact coherent query on four genuine clause streams."""

from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

import numpy as np

from addressing_every_field_of_a_public_hall_candidate import CandidateBits
from check_a_single_stock_file_on_signed_path_projections import read_board
from check_fixed_candidate_distances_on_complete_numbered_words import score
from check_one_degree_file_on_original_matching_supergraphs import co_graph, dimacs_rows
from check_original_hamming_votes_and_low_loss_on_five_lane_hall_inputs import all_cliques, write_body
from fixed_candidate_distances_on_succinct_hall_boards import candidate_selection, distance_by_prefixes
from physical_clause_queries_on_a_two_lane_hall_clock import TwoLaneBoard
from random_access_five_lane_hall_words import word_size
from width_three_consequences_of_numbered_clique_panels import public_host


def recover(folder):
    n = 13
    host = public_host(2*n+2)
    body = folder/"public.cnf"
    count = write_body(body, host, n)
    offset = body.stat().st_size
    baseline = all_fails = None
    distances = [[], []]
    for mask in range(4):
        board = TwoLaneBoard(2, lambda i: mask >> i & 1, extra=1)
        assert board.side == n and board.clauses == count
        missing = sum(1 << (i*n+j) for i in range(n) for j in board.neighbors(i))
        path = folder/"received.cnf"
        copyfile(body, path)
        with path.open("ab") as out:
            out.write(dimacs_rows(host.printed_permissions(co_graph(n, missing))))
        observed = read_board(host, n, path, offset)
        assert observed == missing
        with path.open("rb") as raw:
            raw.seek(offset)
            suffix = np.fromstring(raw.read().decode("ascii"), sep=" ", dtype=np.int32).reshape(-1, 4)
        assert np.all(suffix[:, 3] == 0)
        if baseline is None:
            baseline = suffix.copy()
        flips = np.nonzero(np.any(baseline != suffix, axis=1))[0]
        changed = {board.body+int(i)+1 for i in flips}
        predicted = {rank for j in (0, 1) if mask >> j & 1 for rank in board.toggle_rows(j)}
        assert changed == predicted and len(changed) == 8*mask.bit_count()
        assert np.array_equal(suffix[:, (0, 2, 3)], baseline[:, (0, 2, 3)])
        assert np.array_equal(suffix[flips, 1], -baseline[flips, 1])
        named = [board.representative(i) for i in (0, 1)]
        signs = [1-2*int(suffix[j-board.body-1, 1] < 0) for j in named]
        amplitude = (signs[0]+signs[1], signs[0]-signs[1])
        answer = int(bool(amplitude[1]))
        assert answer == (mask.bit_count() % 2) and amplitude[answer]**2 == 4

        cliques = all_cliques(n, observed)
        assert len(cliques) == 1
        sel = [(cliques[0] >> i) & 1 for i in range(board.V)]
        guide = candidate_selection(board)
        prefix = (0, mask & 1, (mask & 1) ^ (mask >> 1))
        legal = CandidateBits(n, lambda i: board.witness_prefix(i, prefix.__getitem__))
        public = CandidateBits(n, board.candidate_prefix)
        full = []
        for oracle, selected in ((legal, sel), (public, guide)):
            target = bytearray(word_size(n)+1)
            target[1:] = bytearray(oracle.bit(i) for i in range(1, len(target)))
            actual = host.lift({i+1 for i, bit in enumerate(selected) if bit})
            actual.extend(bytes(3*len(host.permissions)))
            assert actual == target
            full.append(np.frombuffer(target, dtype=np.uint8))
        diff = int(np.count_nonzero(full[0] != full[1]))
        assert diff == distance_by_prefixes(sel, guide)
        distances[answer].append(diff)
        rows, failed, digest = score(path, full[0] | (full[1] << 1), 1)
        assert len(failed) == 2 and rows == count
        if all_fails is not None:
            assert failed == all_fails
        all_fails = failed
        print("Swap mask, literal query rows, signed pair amplitudes times two, changed rows,",
              "unique original distance, clause count and file SHA-256",
              mask, named, amplitude, len(changed), diff, count, digest, flush=True)
    assert max(distances[0]) < min(distances[1])
    print("Same two failing signed rows and all finite distances by answer", all_fails,
          distances, flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="two-lane-raw-queries-") as name:
        recover(Path(name))
