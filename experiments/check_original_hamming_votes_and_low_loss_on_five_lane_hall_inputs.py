"""Read the complete original files and every alternative word on the first five-lane clocks."""

import argparse
from hashlib import sha256
from itertools import islice
from pathlib import Path
from random import Random
from shutil import copyfile
from tempfile import TemporaryDirectory

import numpy as np

from check_a_single_stock_file_on_signed_path_projections import read_board
from check_one_degree_file_on_original_matching_supergraphs import co_graph, dimacs_rows
from forced_hall_bits_of_satisfiable_reversible_orbit_boards import source_board
from random_access_five_lane_hall_words import (
    FiveLaneBoard, SubdividedBoard, marked_field, marker_size, sample_field, word_size,
)
from width_three_consequences_of_numbered_clique_panels import public_host


def all_cliques(side, missing):
    mask = (1 << side)-1
    neighbors = [(missing >> (i*side)) & mask for i in range(side)]
    result = []
    for left in range(1 << side):
        seen = 0
        for i, adjacent in enumerate(neighbors):
            if left >> i & 1:
                seen |= adjacent
        deficit = left.bit_count()-seen.bit_count()
        assert deficit <= 1
        if deficit == 1:
            result.append(left | ((mask ^ seen) << side))
    return result


def write_body(path, host, side):
    clauses = len(host.clauses)+8*len(host.permissions)
    assert word_size(side) == len(host.fields)+3*len(host.permissions)
    with path.open("wb") as out:
        out.write(f"p cnf {word_size(side)} {clauses}\n".encode("ascii"))
        it = iter(host.clauses)
        while block := list(islice(it, 32768)):
            out.write(dimacs_rows(block))
    return clauses


def rescore(path, fields, words, expected):
    all_bits = (1 << (words+1))-1
    solutions = (1 << words)-1
    total = losses = 0
    digest = sha256()
    with path.open("rb") as stream:
        digest.update(stream.readline())
        while block := stream.readlines(1 << 20):
            text = b"".join(block)
            digest.update(text)
            data = np.fromstring(text, dtype=np.int32, sep=" ").reshape(-1, 4)
            assert np.all(data[:, 3] == 0)
            rows = data[:, :3]
            values = fields[np.abs(rows)]
            values ^= np.where(rows < 0, all_bits, 0).astype(np.uint16)
            accepted = np.bitwise_or.reduce(values, axis=1)
            assert np.all((accepted & solutions) == solutions)
            total += len(accepted)
            losses += int(np.count_nonzero((accepted >> words) == 0))
    assert total == expected and losses == 12
    return digest.hexdigest(), losses


def audit(folder, side):
    host = public_host(2*side+2)
    body = folder/"public-body.cnf"
    clauses = write_body(body, host, side)
    suffix = body.stat().st_size
    for truth in (False, True):
        matrix = () if truth else ((),)
        board = (SubdividedBoard(source_board("", matrix)) if side == 8
                 else FiveLaneBoard("", matrix))
        assert board.side == side
        nbits = word_size(side)
        missing = sum(1 << (i*side+j) for i in range(side) for j in board.neighbors(i))
        path = folder/"received.cnf"
        copyfile(body, path)
        with path.open("ab") as out:
            out.write(dimacs_rows(host.printed_permissions(co_graph(side, missing))))
        raw = read_board(host, side, path, suffix)
        assert raw == missing
        cliques = all_cliques(side, raw)
        assert len(cliques) == (1 if side == 8 else 8)
        masks = [marked_field(board, j) for j in range(marker_size(board))]
        sites = np.array([s for s, _ in masks])
        signs = np.array([v for _, v in masks], dtype=np.uint8)
        assert len(set(sites)) == len(sites) and sites.min() > 0 and sites.max() <= nbits
        rng = Random(501)
        assert all(sample_field(board, rng.getrandbits) in masks for _ in range(100))
        fields = np.zeros(nbits+1, dtype=np.uint16)
        digests = set()
        for i, clique in enumerate([*cliques, 0]):
            chosen = {v+1 for v in range(2*side) if clique >> v & 1}
            word = host.lift(chosen)
            word.extend(bytes(3*len(host.permissions)))
            values = np.frombuffer(word, dtype=np.uint8)
            fields |= values.astype(np.uint16) << i
            votes = values[sites] ^ signs
            if i == len(cliques):
                assert int(votes.sum()) == 0
            else:
                assert np.all(votes == truth)
                digest = sha256(bytes(word[1:])).hexdigest()
                assert digest not in digests
                digests.add(digest)
                # Place the entire error budget in the most damaging named positions.
                budget = nbits//12800
                values[sites[:budget]] ^= 1
                after = values[sites] ^ signs
                assert int(np.count_nonzero(after != truth)) == budget < len(votes)//4
                assert (after.sum() > len(votes)/2) == truth
                values[sites[:budget]] ^= 1
                half = sites[:len(votes)//2]
                values[half] ^= 1
                assert int((values[sites] ^ signs).sum())*2 == len(votes)
                values[half] ^= 1
                assert sha256(bytes(word[1:])).hexdigest() == digest
        tape, loss = rescore(path, fields, len(cliques), clauses)
        print("Layout, truth, side, full sites/clauses, cliques, marked fields, concentrated "
              "errors, all-zero selection loss and tape digest:", type(board).__name__, truth,
              side, nbits, clauses, len(cliques), len(masks), nbits//12800, loss, tape, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sides", type=int, nargs="+", choices=(8, 10), default=(8, 10))
    args = parser.parse_args()
    with TemporaryDirectory(prefix="hamming-hall-fields-") as folder:
        for n in args.sides:
            audit(Path(folder), n)
