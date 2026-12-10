"""Score determinant-generated physical words and an affine relaxation on two source signs."""

from hashlib import sha256
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import numpy as np

from check_acquired_source_prefixes_on_two_complete_hall_files import score
from matching_parity_prefixes_for_overlapping_hall_source_layers import TypedLayerSelector
from prefix_parities_from_overlapping_terms_and_decomposable_circuits import (
    ArithmeticSelector, relation, word_from_circuit, word_from_terms,
)
from streaming_the_original_half_clique_rows_for_prefix_word_checks import StreamedHost, batches


def parents(a, b):
    sites = (0, 1, 2)
    prior = ArithmeticSelector(3)
    def gate(mask):
        return relation(prior, sites, lambda bits:
                        (mask >> sum(x << i for i, x in enumerate(bits))) & 1)
    prior.join("and", gate(a), gate(b))
    try:
        word_from_circuit(prior)
    except ValueError:
        pass
    else:
        raise AssertionError("The supplied growing-boundary reader unexpectedly accepted at zero")
    _, conditioned = word_from_circuit(prior, boundary_cap=3, extra=1)
    _, listed = word_from_terms(3, [(7, j) for j in range(8) if (a & b) >> j & 1],
                                overlap_cap=1, extra=1)
    return conditioned, listed


def run(folder):
    n = 37
    layout = StreamedHost(n)
    path = folder/"received.i32"
    with path.open("wb") as out:
        for rows in layout.body():
            np.asarray(rows, dtype="<i4").tofile(out)
    public_bytes = path.stat().st_size
    ports = (0, 1, 2)
    hull = TypedLayerSelector(3, [(ports, 150)], [(ports, 150)])
    _, affine = hull.physical_word(extra=1)
    negative = layout.materialize([affine.chosen(j) for j in range(2*n+2)])
    rng = Random(49572)
    for mask in (22, 134):
        source = TypedLayerSelector(3, [(ports, 22)], [(ports, mask)])
        board, word = source.physical_word(extra=1)
        assert board.side == n
        conditioned, listed = parents(22, mask)
        missing = sum(1 << (i*n+j) for i in range(n) for j in board.neighbors(i))
        with path.open("r+b") as out:
            out.seek(public_bytes)
            np.asarray(layout.suffix(missing), dtype="<i4").tofile(out)
            out.truncate()
        with path.open("rb") as inp:
            inp.seek(public_bytes)
            suffix = np.frombuffer(inp.read(), dtype="<i4").reshape(-1, 3)
        received = [{j for j in range(n) if suffix[board.final_row(i, j)-board.body-1, 1] > 0}
                    for i in range(n)]
        assert all(len(row) == 2 for row in received) and received[board.s] == received[board.t]
        union = set()
        v = board.t
        while v not in union:
            union.add(v)
            only, = received[v]-{v}
            v = only
        assert v == board.t and board.s not in union
        selected = [int(i in union or i == board.s) for i in range(n)]
        selected += [int(i not in union) for i in range(n)]+[0, 0]
        actual = layout.materialize(selected)
        assert all(word.chosen(i) == v for i, v in enumerate(selected))
        for start, stop in batches(len(actual)-1, size=65536):
            addressed = np.fromiter((word.bit(i+1) for i in range(start, stop)),
                                    dtype=np.uint8, count=stop-start)
            assert np.array_equal(addressed, actual[start+1:stop+1])
        sites = [2, 9, len(actual)-1, *(rng.randrange(1, len(actual)) for _ in range(4096))]
        assert all(word.bit(i) == conditioned.bit(i) == listed.bit(i) == int(actual[i]) for i in sites)
        assert word.bit(2) == int(mask == 22) and word.bit(9) != word.bit(2)
        packed = actual | (negative << 1)
        failures = []
        total = 0
        digest = sha256()
        with path.open("rb") as inp:
            while block := inp.read(12*32768):
                digest.update(block)
                rows = np.frombuffer(block, dtype="<i4").reshape(-1, 3)
                pass_bits = score(rows, packed)
                assert np.all(pass_bits & 1)
                failures.extend(total+int(i)+1 for i in np.flatnonzero((pass_bits & 2) == 0))
                total += len(rows)
        assert total == board.clauses and failures
        assert all(i > board.body and (i-board.body) % 8 == 0 for i in failures)
        print("Local mask, protected bits, full sites/clauses, matching and affine losses,",
              "failed original row numbers, lookups by both prior methods and stream SHA-256",
              mask, (word.bit(2), word.bit(9)), len(actual)-1, total, (0, len(failures)),
              failures, len(sites), digest.hexdigest(), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="matching-prefix-witness-") as tmp:
        run(Path(tmp))
