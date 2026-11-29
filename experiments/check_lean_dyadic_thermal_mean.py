"""Replay the finite dyadic mean certificate on exact weighted spectra and the pinned Lean kernel."""

import argparse
import os
import re
import subprocess
import tempfile
from itertools import product
from pathlib import Path

from check_lean_robust_decoder import MODULES


def exact_means():
    passed = equal = 0
    for weights in product(range(4), repeat=4):
        mass = sum(weights)
        numerator = sum(loss * weight for loss, weight in enumerate(weights))
        tilted = sum(2**loss * weight for loss, weight in enumerate(weights))
        for denominator in range(1, 7):
            for budget in range(3 * denominator + 1):
                if tilted**denominator <= 2**budget * mass**denominator:
                    assert denominator * numerator <= budget * mass
                    passed += 1
                    equal += denominator * numerator == budget * mass
    assert (passed, equal) == (7257, 141)
    return passed, equal


def verify(executable):
    directory = Path(__file__).resolve().parents[1] / "lean"
    command = [executable, "-t", "0", "-s", "131072", "--root=."]
    version = subprocess.check_output([executable, "--version"], cwd=directory, text=True)
    assert "4.19.0" in version and "6caaee842e94" in version
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        for name in (*MODULES[:5], "DyadicThermalMean"):
            subprocess.run([*command, "-o", str(Path(temp) / (name + ".olean")), name + ".lean"],
                           cwd=directory, env=env, check=True)
        declarations = ("RobustLift.Dyadic.tangent", "RobustLift.Dyadic.mean_of_ratio")
        source = "import DyadicThermalMean\n" + "".join(f"#print axioms {name}\n" for name in declarations)
        report = subprocess.check_output([*command, "--stdin"], cwd=directory, env=env, input=source, text=True)
        for name in declarations:
            line = next(row for row in report.splitlines() if row.startswith(f"'{name}'"))
            if "does not depend on any axioms" not in line:
                axioms = re.search(r"depends on axioms:\s*\[([^]]*)\]", line)
                assert axioms and set(axioms[1].split(", ")) <= {"propext", "Quot.sound"}
        print(report.rstrip())
    passed, equal = exact_means()
    print(f"Checked {passed:,} dyadic secants, including {equal} equalities.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    verify(parser.parse_args().lean)
