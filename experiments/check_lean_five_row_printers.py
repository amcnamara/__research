"""Compare Lean's signed integer rows and constructed words with the original Python printer."""

import argparse
import os
import subprocess
import tempfile
from itertools import chain, product
from pathlib import Path

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native


LAYOUTS = (
    ((3, 1, 4), (2, 4, 3)),
    ((4, 3, 2), (4, 3, 2)),
    ((1, 2, 3), (3, 2, 4)),
)


def replay(lean):
    directory = Path(__file__).resolve().parents[1] / "lean"
    with tempfile.TemporaryDirectory() as build:
        target = str(Path(build) / "FiveRowLoss.olean")
        subprocess.run([lean, "--trust=0", "-o", target, "FiveRowLoss.lean"],
                       cwd=directory, check=True)
        environment = os.environ.copy()
        environment["LEAN_PATH"] = os.pathsep.join(filter(None, (build, environment.get("LEAN_PATH"))))
        run = subprocess.run([lean, "--run", "FiveRowReplay.lean"], cwd=directory,
                             env=environment, text=True, stdout=subprocess.PIPE)
        if run.returncode:
            raise RuntimeError(run.stdout)
    return run.stdout.splitlines()


def compare(lines):
    seen = set()
    row_total = word_total = 0
    for line in lines:
        key, emitted, witnesses = line.split("|")
        layout, signs, mode = map(int, key.split())
        assert mode in (0, 1) and (layout, signs, mode) not in seen
        seen.add((layout, signs, mode))
        clauses = [tuple(-s if signs & (1 << (3*i+j)) else s for j, s in enumerate(sites))
                   for i, sites in enumerate(LAYOUTS[layout])]
        anchor, last, blocks = print_native(clauses, bool(mode))
        rows = list(chain.from_iterable(blocks))
        assert list(map(int, emitted.split())) == list(chain.from_iterable(rows))
        assert len(rows) == 2*(19+6*mode) and last == 5+2*(10+3*mode)
        row_total += len(rows)
        source, native = literal_masks(clauses), literal_masks(rows)
        words = list(map(int, witnesses.split()))
        for word, (raw, root) in zip(words, product(range(16), range(2)), strict=True):
            assert 0 <= word < 1 << last and word & 15 == raw
            assert (word >> (anchor-1)) & 1 == root
            assert loss(native, word) == loss(source, raw)
            word_total += 1
    assert seen == set(product(range(len(LAYOUTS)), range(64), range(2)))
    return len(seen), row_total, word_total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable managed by the pinned toolchain")
    args = parser.parse_args()
    print("Compared integer prints, signed rows and complete attaining words", *compare(replay(args.lean)))
