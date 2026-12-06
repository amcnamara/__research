"""Re-read the unmarked prism receiver's complete words on the signed integer file."""

import argparse
import hashlib
from pathlib import Path
from struct import Struct
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

import reading_cubic_flows_without_marked_vertex_planes as flow
from check_unmarked_cubic_flows_on_numbered_sat import RAW_FILES, emit


def check_file(path):
    count, n, expected = RAW_FILES[path.name]
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected and len(data) == 12 * count
    signed = tuple(Struct("<iii").iter_unpack(data))
    observed = []
    native_solver = flow.unmarked_flow_solution

    def solve(equations, holes, record=None):
        report = {} if record is None else record
        result = native_solver(equations, holes, report)
        observed.append(dict(report))
        assert all(((result & v).bit_count() & 1) == b for v, b in equations)
        assert all(any(((result & v).bit_count() & 1) != b for v, b in hole.items()) for hole in holes)
        return result

    with patch.object(flow, "unmarked_flow_solution", solve):
        pair = flow.unmarked_flow_numbered_pair(signed, 4)
    del signed
    array = np.frombuffer(data, dtype="<i4").reshape((-1, 3))
    seen = np.zeros(n + 1, dtype=bool)
    for start in range(0, count, 65_536):
        indices = np.abs(array[start:start + 65_536])
        assert int(indices.max()) <= n
        seen[indices] = True
    assert not seen[0] and seen[1:].all()
    digests = []
    scores = []
    for word in pair.words:
        assert len(word) == n and all(1 <= v <= n and bit in (0, 1) for v, bit in word.items())
        named = np.fromiter((word[v] for v in range(1, n+1)), dtype=np.uint8, count=n)
        digests.append(hashlib.sha256(named.data).hexdigest())
        failed = 0
        for start in range(0, count, 65_536):
            rows = array[start:start + 65_536]
            failed += int(np.all(named[np.abs(rows)-1] == (rows < 0), axis=1).sum())
        scores.append(failed)
    assert tuple(scores) == pair.costs == (0, 0)
    if path.name == "unmarked-prism-bare.rows":
        assert digests == ["341f76398bbe32b1dcecbde2ec6aee2ef31ac30773985dd6ffce93130fa67ba7",
                           "72f17201b80cf18cf57aeb2f37eee3118136061f0fa00251b8c44933e1e8a241"]
        assert len(observed) == 1
        assert [observed[0][k] for k in ("classes","marked_ones","triples","stars","separating")] == [9,16,7,6,1]
    print(path.name, expected, "names", n, "literal rows", count, "word hashes", digests,
          "scores", scores, "method", getattr(pair, "method", None), "geometry reports", observed, flush=True)
    return observed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receive", type=Path)
    args = parser.parse_args()
    if args.receive:
        check_file(args.receive)
    else:
        with TemporaryDirectory() as work:
            directory = Path(work)
            emit(directory)
            check_file(directory / "unmarked-prism-bare.rows")
