#!/usr/bin/env python3
"""Compare the raw three-port contraction against four ordinary branch orders."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import shutil
import subprocess

from sharing_circle_baseline import decode_rows, junctions, require, solve, span


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", type=int, default=6,
                        help="number of block sizes to test, starting at two blocks")
    parser.add_argument("--lake", help="path to the Lake executable")
    args = parser.parse_args()
    require(args.sizes > 0, "Use at least one block size")
    repo = Path(__file__).resolve().parents[1]
    lake = args.lake or shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    subprocess.run([lake, "-KwarningAsError=true", "build", "PhysicalPnp.WiringCurveControls"],
                   cwd=repo, check=True, stdout=subprocess.DEVNULL)
    raw = subprocess.run([lake, "env", "lean", "-DwarningAsError=true", "--run",
                          "scripts/WiringCurveWords.lean", str(args.sizes)],
                         cwd=repo, check=True, capture_output=True, text=True).stdout
    lines = raw.splitlines()
    require(len(lines) == 2 * (2**args.sizes - 1), "Unexpected file count")
    runs = {}
    words = set()
    for line in lines:
        k_text, mask_text, answer, bits = line.split("\t")
        k, mask, yes = int(k_text), int(mask_text), answer == "1"
        require(k in range(2, 2 + args.sizes) and mask in range(2**(k-2)), "Bad fixture address")
        require(bits not in words, "Two wiring programs serialized to the same file")
        words.add(bits)
        rows = junctions(decode_rows(bits))
        bucket = runs.setdefault((k, yes, len(bits)), [])
        for high_address, false_first in product((False, True), repeat=2):
            count = Counter()
            require(solve(rows, {}, high_address, false_first, count) == yes,
                    f"Propagation/branching and the raw coefficient disagree for {(k, mask, yes)}")
            bucket.append(count)
    print("blocks verdict raw_bits files forks splits matching_calls")
    require(len(runs) == 2*args.sizes, "Matched sizes disagree")
    for (k, yes, size), reports in sorted(runs.items()):
        require(len(reports) == 4*2**(k-2), "Missing branch-order results")
        require((k, not yes, size) in runs, "Opposite decisions have different encoded sizes")
        print(k, "YES" if yes else "NO", size, len(reports)//4,
              *(span(reports, key) for key in ("forks", "splits", "matching")))
    print(f"Checked {len(lines)} distinct raw words in {4*len(lines)} runs.")


if __name__ == "__main__":
    main()
