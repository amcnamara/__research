"""Kernel-check the intact partition and compare its gates and wire coordinates with the physical lift."""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

from check_lean_robust_decoder import MODULES
from check_lean_positive_syndrome_partition import POSITIVE
from check_positive_wire_contraction_for_the_robust_row_mean import logical_controls


INTACT = ("RobustIntactWire",)
CHECKED = ("grid_constant", "hub_wire_bit", "clean_active_model")


def shear_neighborhoods():
    pairs = 0
    for side in range(1, 26):
        for x in range(side):
            for y in range(side):
                a = (x-2*y) % side
                first = ((a+2*y) % side, y)
                second = ((a+2*y+1) % side, y)
                b = (y-2*x) % side
                third = (x, (b+2*x) % side)
                fourth = (x, (b+2*x+1) % side)
                assert first == third == (x, y)
                assert second == ((x+1) % side, y)
                assert fourth == (x, (y+1) % side)
                pairs += 2
    return pairs


def verify(executable):
    directory = Path(__file__).resolve().parents[1] / "lean"
    version = subprocess.check_output([executable, "--version"], cwd=directory, text=True)
    assert "version 4.19.0," in version and "6caaee842e94" in version, version
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        cmd = [executable, "-t", "0", "-s", "131072", "--root=."]
        for name in (*MODULES, *POSITIVE, *INTACT):
            subprocess.run([*cmd, "-o", str(Path(temp) / (name+".olean")), name+".lean"],
                           cwd=directory, env=env, check=True)
        source = "".join(f"import {name}\n" for name in INTACT)
        source += "".join(f"#print axioms RobustLift.Positive.{name}\n" for name in CHECKED)
        report = subprocess.check_output([*cmd, "--stdin"], cwd=directory, env=env, input=source, text=True)
        print(report.rstrip(), flush=True)
        axioms = dict(re.findall(r"'RobustLift.Positive.([^']+)' depends on axioms:\s*\[([^]]*)\]", report))
        assert set(axioms) == set(CHECKED)
        assert all(set(map(str.strip, value.split(","))) <= {"propext", "Quot.sound"}
                   for value in axioms.values())
    pairs = shear_neighborhoods()
    clauses = logical_controls()
    assert pairs == 11050 and clauses == (64, 16)
    print(f"Matched {pairs} neighboring shear pairs, {clauses[0]} signed clause tables and {clauses[1]} contractions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    verify(parser.parse_args().lean)
