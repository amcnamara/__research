"""Rebuild the positive syndrome comparison at trust zero and replay its literal partitions."""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

from check_lean_robust_decoder import MODULES
from check_positive_wire_contraction_for_the_robust_row_mean import actual_syndromes, literal_coset_partitions


CHECKED = (
    "RobustLift.four_charged_hubs", "RobustLift.Positive.five_gap",
    "RobustLift.Positive.marks_paid", "RobustLift.Positive.literal_gate_sum",
    "RobustLift.Positive.paired_cross_charge", "RobustLift.Positive.align_same_shift",
    "RobustLift.Positive.free_active", "RobustLift.Positive.free_clean",
    "RobustLift.Positive.mate_twice", "RobustLift.Positive.mate_row",
    "RobustLift.Positive.paired_cross_loss", "RobustLift.Positive.kernel_multiplicity",
    "RobustLift.Positive.matched_loss", "RobustLift.Positive.matched_atom",
    "RobustLift.Positive.coset_mass", "RobustLift.Positive.all_slices",
    "RobustLift.Positive.partition_comparison",
)
POSITIVE = (
    "RobustSyndromeCharge", "RobustPositiveGate", "RobustSyndromeSection",
    "PositiveSyndromeSum", "RobustSyndromePairing", "RobustSyndromeFiber",
    "RobustPositivePartition",
)


def verify(executable):
    directory = Path(__file__).resolve().parents[1] / "lean"
    version = subprocess.check_output([executable, "--version"], cwd=directory, text=True).strip()
    if "version 4.19.0," not in version or "6caaee842e94" not in version:
        raise ValueError(f"wrong Lean toolchain: {version}")
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        command = [executable, "-t", "0", "-s", "131072", "--root=."]
        for mod in (*MODULES, *POSITIVE):
            subprocess.run([*command, "-o", str(Path(tmp)/(mod+".olean")), mod+".lean"],
                           cwd=directory, env=env, check=True)
        source = "".join(f"import {name}\n" for name in POSITIVE)
        source += "".join(f"#print axioms {name}\n" for name in CHECKED)
        audit = subprocess.run([*command, "--stdin"], cwd=directory, env=env, check=True,
                               input=source, text=True, capture_output=True).stdout
        print(version, flush=True)
        print(audit.rstrip(), flush=True)
        found = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", audit))
        assert set(found) == set(CHECKED)
        assert all(set(map(str.strip, axioms.split(","))) <= {"propext", "Quot.sound"}
                   for axioms in found.values())
    slices = actual_syndromes()
    absolute = literal_coset_partitions()
    assert sum(slices.values()) == 223 and slices[True, True] == 180
    assert absolute == (3072, 9)
    print("Numbered syndrome slices and literal absolute comparisons", slices, absolute)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    verify(parser.parse_args().lean)
