"""Read the full original clause files for both signs of the three-variable overlapping DNF."""

from hashlib import sha256
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import numpy as np

from check_one_degree_file_on_original_matching_supergraphs import co_graph
from prefix_parities_from_overlapping_terms_and_decomposable_circuits import (
    ArithmeticSelector, TermUnion, cube_prefix, named_word, word_from_circuit, word_from_terms,
)
from streaming_the_original_half_clique_rows_for_prefix_word_checks import StreamedHost, batches
from width_three_consequences_of_numbered_clique_panels import public_host


def disjoint_description(short_last):
    c = ArithmeticSelector(3)
    z, b, a = c.variables
    na, nz = (c.join("xor", c.one, v) for v in (a, z))
    when_zero = c.join("xor", a, c.join("and", na, b))
    when_one = c.join("and", na, c.join("xor", c.one, b)) if short_last else na
    c.join("xor", c.join("and", nz, when_zero), c.join("and", z, when_one))
    return c


def small_printer():
    checked = 0
    for n in (2, 3):
        actual = public_host(2*n+2)
        streamed = StreamedHost(n)
        first = 0
        for block in streamed.body():
            assert np.array_equal(block, actual.clauses[first:first+len(block)])
            first += len(block)
        assert first == len(actual.clauses)
        missing = (1 << (n*n))-3
        assert np.array_equal(streamed.suffix(missing), tuple(actual.printed_permissions(co_graph(n, missing))))
        selection = [i % 2 for i in range(2*n+2)]
        real = actual.lift({i+1 for i, v in enumerate(selection) if v})
        real.extend(bytes(3*len(actual.permissions)))
        assert np.array_equal(streamed.materialize(selection), np.frombuffer(real, dtype=np.uint8))
        checked += first+8*len(actual.permissions)
    print("Reference row-for-row equivalence on sides 2 and 3", checked, flush=True)


def score(rows, packed):
    vals = packed[np.abs(rows)] ^ np.where(rows < 0, 3, 0).astype(np.uint8)
    return np.bitwise_or.reduce(vals, axis=1)


def audit(tmp):
    layout = StreamedHost(37)
    path = tmp/"original-clauses.i32"
    with path.open("wb") as output:
        for block in layout.body():
            np.asarray(block, dtype="<i4").tofile(output)
    body_bytes = path.stat().st_size
    seed = Random(74083)
    for short_last in (False, True):
        terms = ((5, 4), (3, 2), (7 if short_last else 5, 1))
        description = TermUnion(3, terms, overlap_cap=2)
        board, word = word_from_terms(3, terms, overlap_cap=2, extra=1)
        _, deterministic = word_from_circuit(disjoint_description(short_last), extra=1)
        _, old = named_word(3, description.value, lambda k: cube_prefix(3, terms, k), extra=1)
        assert board.side == layout.side and word.bit(2) == int(not short_last)
        assert old.bit(2) != word.bit(2)
        cutoff = [description.prefix(i) for i in range(9)]
        same = [disjoint_description(short_last).prefix(i) for i in range(9)]
        assert same == cutoff
        unsigned = [cube_prefix(3, terms, i) for i in range(9)]
        assert [i for i in range(9) if cutoff[i] != unsigned[i]] == [7, 8]
        materialized = []
        for oracle in (word, old):
            selected = [oracle.chosen(i) for i in range(board.V)]
            materialized.append(layout.materialize(selected))
        exact, naive = materialized
        for first, stop in batches(len(exact)-1, size=65536):
            received = np.fromiter((word.bit(i+1) for i in range(first, stop)),
                                   dtype=np.uint8, count=stop-first)
            assert np.array_equal(received, exact[first+1:stop+1])
        sites = [1, 2, 9, 18*layout.m, 18*layout.m+1, 30*layout.m, 30*layout.m+1,
                 len(exact)-1, *(seed.randrange(1, len(exact)) for _ in range(20000))]
        assert all(word.bit(i) == deterministic.bit(i) == int(exact[i]) for i in sites)
        assert all(old.bit(i) == int(naive[i]) for i in sites)
        packed = exact | (naive << 1)

        missing = sum(1 << (board.side*i+j) for i in range(board.side) for j in board.neighbors(i))
        with path.open("r+b") as output:
            output.seek(body_bytes)
            np.asarray(layout.suffix(missing), dtype="<i4").tofile(output)
            output.truncate()
        total = 0
        digest = sha256()
        wrong = []
        with path.open("rb") as input_file:
            while block := input_file.read(12*32768):
                digest.update(block)
                rows = np.frombuffer(block, dtype="<i4").reshape(-1, 3)
                values = score(rows, packed)
                assert np.all(values & 1)
                wrong.extend((total+int(i)+1) for i in np.flatnonzero((values & 2) == 0))
                total += len(rows)
        assert total == board.clauses and len(wrong) > 0
        assert all(i > board.body and (i-board.body) % 8 == 0 for i in wrong)
        addressed = [board.inspected_clause(i) for i in wrong]
        assert all(j == 6 for _, j in addressed)
        print("DNF sign, prefixes 7/8, original variables, clauses, correct/naive losses,",
              "failed rows, indexed probes and ordered int32 SHA-256", short_last, cutoff[7:],
              len(exact)-1, total, (0, len(wrong)), wrong, len(sites), digest.hexdigest(), flush=True)


if __name__ == "__main__":
    small_printer()
    with TemporaryDirectory(prefix="overlapping-hall-terms-") as folder:
        audit(Path(folder))
