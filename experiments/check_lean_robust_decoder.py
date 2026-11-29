"""Build the robust decoder at trust zero and compare all numbered rows, words, and decoded losses."""

import argparse
import os
import re
import subprocess
import tempfile
from itertools import product
from pathlib import Path

from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, twin_pairs


MODULES = (
    "RobustQuartet", "RobustModules", "RobustGate", "RobustHub", "RobustWire", "RobustProgram",
    "RobustIncidence", "RobustWiring", "RobustDecoder", "RobustEncoder", "RobustRouting", "RobustNumbering",
)
THEOREMS = (
    "decoder_loss", "encoder_attains", "decoder_recovers_every_source_literal",
    "printed_length", "direct_equals_gluing", "original_injective",
)
SOURCES = (
    [(-1, -2, -3)],
    [(3, 1, 2)],
    [(-7, 2, 5), (5, -7, -2)],
    [tuple((j + 1) * (-1 if mask & (1 << j) else 1) for j in range(3)) for mask in range(8)],
)


def score(signed, word, fibers):
    bits = [0]
    for pair in twin_pairs(word, fibers):
        bits.extend((pair & 1, pair >> 1))
    return sum(not (bits[abs(a)] ^ (a < 0) ^ bits[abs(b)] ^ (b < 0) ^ bits[abs(c)] ^ (c < 0))
               for a, b, c in signed)


def compare(lines):
    num_rows = num_words = num_probes = positions = checks = 0
    for idx, clauses in enumerate(SOURCES):
        lift = RobustMatchingLift(clauses, hub_side=13)
        signed = list(lift.signed_rows())
        hubs = sum(map(len, lift.hubs.values()))
        gates = len(lift.gates)
        assert next(lines).split() == list(map(str, ("I", idx, gates, hubs, lift.fibers, 39*hubs, len(signed))))
        assert len(signed) == 496*gates + 624*hubs
        checks += 39*hubs
        if idx == 0:
            positions = 90*gates + 39*hubs
            assert next(lines).split() == ["A", str(positions)]
        for expected in signed:
            tag, *arrived = next(lines).split()
            assert tag == "R" and tuple(map(int, arrived)) == expected, (idx, expected, arrived)
        num_rows += len(signed)
        variables = lift.variables
        failure_counts = set()
        for mask, root in product(range(1 << len(variables)), range(2)):
            tag, other_mask, other_root, digits = next(lines).split()
            assert (tag, int(other_mask), int(other_root)) == ("W", mask, root) and len(digits) == lift.fibers
            word = int(digits[::-1], 4)
            old = {v: (mask >> j) & 1 for j, v in enumerate(variables)}
            assert word == lift.encode(old, root)
            decoded = lift.round_wires(word)
            assert all(old[v] == decoded[v] for v in variables)
            loss = lift.old_loss(old)
            assert score(signed, word, lift.fibers) == 4*gates + 2*loss
            failure_counts.add(loss)
            num_words += 1
        assert failure_counts == ({1} if idx == 3 else {0, 1})
        for probe in range(6):
            tag, index, bits, loss, h, digits = next(lines).split()
            assert (tag, int(index)) == ("D", probe) and len(digits) == lift.fibers
            word = int(digits[::-1], 4)
            decoded = lift.round_wires(word)
            assert bits == "".join(str(decoded[v]) for v in variables)
            assert int(loss) == lift.old_loss(decoded)
            assert int(h) == score(signed, word, lift.fibers)
            assert int(h) >= 4*gates + 2*int(loss)
            num_probes += 1
        assert next(lines).strip() == "E"
        print(f"Fixture {idx} passed with {len(signed)} rows, {gates} gates, {hubs} hubs and {lift.fibers} fibers.")
    assert next(lines, None) is None
    print(f"Matched {num_rows} numbered rows, {num_words} full encodings and {num_probes} raw-word probes.")
    print(f"Checked {checks} direct hub writes and {positions} addresses against the uncached Lean definitions.")


def build_and_replay(lean):
    directory = Path(__file__).resolve().parents[1] / "lean"
    with tempfile.TemporaryDirectory() as tmp:
        output = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        def run(opts, **kwargs):
            return subprocess.run([lean, "-t", "0", "-s", "131072", "--root=.", *opts],
                                  cwd=directory, env=env, check=True, text=True, **kwargs)
        version = subprocess.check_output([lean, "--version"], cwd=directory, text=True).strip()
        assert "version 4.19.0," in version and "6caaee842e94" in version, version
        for mod in MODULES:
            run(["-o", str(output / f"{mod}.olean"), f"{mod}.lean"])
        audit = "import RobustEncoder\nimport RobustNumbering\n"
        audit += "".join(f"#print axioms RobustLift.{name}\n" for name in THEOREMS)
        ax = run(["--stdin"], input=audit, capture_output=True).stdout
        print(ax.rstrip())
        found = dict(re.findall(r"'RobustLift\.(\w+)' depends on axioms:\s*\[([^]]*)\]", ax))
        assert set(found) == set(THEOREMS)
        for assumptions in found.values():
            assert set(map(str.strip, assumptions.split(","))) <= {"propext", "Quot.sound"}
        with (output / "literal-replay.txt").open("w+") as raw:
            run(["--run", "RobustReplay.lean"], stdout=raw)
            raw.seek(0)
            compare(iter(raw))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean", help="Executable for the pinned Lean 4.19.0 toolchain.")
    build_and_replay(p.parse_args().lean)
