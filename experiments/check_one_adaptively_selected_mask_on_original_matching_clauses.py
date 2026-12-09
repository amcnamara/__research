"""Run one query-selected frozen mask on the unchanged numbered DIMACS tape."""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from check_a_single_threshold_unit_on_the_protected_matching_histogram import read_hall_word
from check_one_degree_file_on_original_matching_supergraphs import (
    STOCK_SOURCE, co_graph, dimacs_rows, score_repair, stock,
)
from check_one_stock_file_on_minimal_missing_matchings import written_checker
from fixed_permission_masks_on_numbered_matching_supergraphs import masked_file, triangular_missing
from fixed_stock_file_for_matching_shore_degrees import build as shore_file
from one_permissive_pivot_file_for_minimal_missing_matchings import build
from selecting_one_permission_mask_from_original_matching_entries import (
    NumberedSwitchReader, ferrers_mask, one_extra_named_mask, parked_row_mask, select_mask,
)
from unlabelled_degree_histogram_in_one_matching_proof import build as histogram_file


def execute_reader(path, host, body_length, selector):
    with path.open("rb") as stream:
        # The canonical header and entire ordinary body are public at this side.
        # The offset index belongs to the tape transport, never to the query policy.
        stream.seek(body_length)
        positions = []
        for _ in range(8 * len(host.permissions)):
            positions.append(stream.tell())
            assert stream.readline()
        size = stream.tell()
        assert not stream.read(1)

        def line_at(number):
            stream.seek(positions[number - len(host.clauses)])
            return stream.readline()

        read = NumberedSwitchReader(host, 4, line_at)
        answer = selector(4, read)
        assert len({q[2] for q in read.transcript}) == len(read.transcript)
        return answer, read.transcript, size - body_length


def run(upstream, directory):
    n = 4
    assert sha256((upstream / "drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    checker = upstream / "drat-trim"
    written = written_checker(upstream, directory)
    host, base, _ = build(n)
    base_path = directory / "unmasked.drat"
    base.dump(base_path)
    prior = {}
    for key, source in (("shore", lambda: shore_file(n)), ("histogram", lambda: histogram_file(n, 2))):
        _, other, _ = source()
        prior[key] = directory / (key + ".drat")
        other.dump(prior[key])
        del other
    names = len(host.fields) + 3 * len(host.permissions)
    clauses = len(host.clauses) + 8 * len(host.permissions)
    body = f"p cnf {names} {clauses}\n".encode("ascii") + dimacs_rows(host.clauses)
    template = base_path.read_bytes()
    enabled = tuple(host.printed_permissions((1,) * len(host.permissions)))
    pads = {frozenset(row) for i, row in enumerate(enabled) if i % 8 != 7}
    assert len(pads) == 7 * len(host.permissions)
    print("Original names, clauses, protected pads, base operations and file SHA-256",
          names, clauses, len(pads), len(base.ops), sha256(template).hexdigest(), flush=True)
    ferrers = triangular_missing((2, 0, 3, 1))
    repair = 33831 ^ (1 << 5)
    for z in (33831, ferrers, 37516, repair, 16952):
        path = directory / "original.cnf"
        path.write_bytes(body + dimacs_rows(host.printed_permissions(co_graph(n, z))))
        before = sha256(path.read_bytes()).hexdigest()
        keep, transcript, indexing_bytes = execute_reader(path, host, len(body), select_mask)
        assert all(value == bool(z & (1 << (n*i+j))) for i, j, _, value in transcript)
        parked, parked_reads, _ = execute_reader(path, host, len(body), parked_row_mask)
        assert parked == keep or z == repair
        if parked != keep:
            parked_file, _ = masked_file(host, base, n, parked)
            parked_path = directory / "parked.drat"
            parked_file.dump(parked_path)
            assert not stock(checker, path, parked_path, ("-f", "-I"))[0]
        one_extra_cost = None
        if z == 16952:
            merged, merged_reads, _ = execute_reader(path, host, len(body), one_extra_named_mask)
            assert merged == keep
            one_extra_cost = len(merged_reads)
        ordered_cost = None
        if z == ferrers:
            ordered, ordered_reads, _ = execute_reader(path, host, len(body), ferrers_mask)
            assert ordered == keep
            ordered_cost = len(ordered_reads)
        file, prologue = masked_file(host, base, n, keep)
        removed = Counter(frozenset(row) for deleted, row in file.ops if deleted)
        assert not any(removed[p] for p in pads)
        selected_path = directory / "selected.drat"
        file.dump(selected_path)
        assert selected_path.read_bytes() == (
            b"".join(("d " + " ".join(map(str, row)) + " 0\n").encode() for row in prologue) + template
        )
        ok, report = stock(checker, path, selected_path, ("-f", "-I"))
        written_ok, _ = stock(written, path, selected_path, ("-f", "-I"))
        assert ok == (z != repair) and not written_ok, (z, report[-12:])
        unmasked, _ = stock(checker, path, base_path, ("-f", "-I"))
        assert not unmasked
        earlier = {key: stock(checker, path, candidate, ("-f", "-I"))[0]
                   for key, candidate in prior.items()}
        if z == 37516:
            assert earlier == {"shore": False, "histogram": True}
        if z == ferrers:
            assert earlier["shore"]
        if z == 33831:
            assert earlier == {"shore": False, "histogram": False}
        hall, word = read_hall_word(path, host)
        word_digest = None
        if z == repair:
            assert hall and score_repair(path, word, expected_rows=clauses) == (before, clauses)
            word_digest = sha256(word[1:]).hexdigest()
        else:
            assert not hall
        assert sha256(path.read_bytes()).hexdigest() == before
        print("Missing board, received reads, chosen mask, ordered reads, tail bytes, prologue, stock/written,"
              " unmasked, shore/histogram, original SHA-256, Hall set/word SHA-256:",
              z, [n*i+j for i, j, _, _ in transcript], keep, ordered_cost, indexing_bytes,
              len(prologue), (ok, written_ok), unmasked, earlier, before, sorted(hall), word_digest, flush=True)
        print("Parking mask, reads and one-extra merged-column reads:",
              parked, len(parked_reads), one_extra_cost, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="original-entry-mask-stock-") as target:
        run(args.upstream.resolve(), Path(target))
