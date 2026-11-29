"""Build the two-bank certificate in an empty directory using a pinned mathlib cache."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
MODULES = (
    "PositiveTriangleBankPolynomials", "TwoBankNativeCost", "PauliBankTriangleGeometry",
    "PackedTriangleComparison", "PauliBankCutoffTransfer", "PauliBankPositiveMass",
    "PauliBankPackedNumbers", "PauliBankTriangleCertificate", "PauliBankBiasControls",
    "PauliBankLiteralRows",
)
THEOREMS = {"binomial_cost", "two_bank_minorant", "twelve_qubit_native_margin", "unequal_signs",
            "optimized_literal_loss", "counted_bernoulli_records"}


SOCKET_MODULES = (
    "PauliSocketTiltParameters", "PauliSocketEqualPairs", "PauliSocketTiltGeometry",
    "PauliSocketTiltDigits", "PauliSocketTiltLaw", "PauliSocketTiltEnvelope",
    "PauliSocketCenterResidual", "PauliSocketLiteralCounts", "PauliSocketThirtyFive",
    "PauliSocketBinomialMode",
)
SOCKET_THEOREMS = {
    "base_rate", "expanded_rate", "cell_error", "cone", "enumerated_cell", "rounded_envelope",
    "reflection_lower", "literal_tilt_exponents", "two_tilt_envelope", "thirty_five_qubit_rate",
    "after_conditioning", "signed_mode_cost",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake-project", type=Path, required=True,
                        help="Lake project with the built mathlib v4.19.0 dependency")
    parser.add_argument("--lake", default="lake", help="Lake executable for Lean 4.19.0")
    parser.add_argument("--socket-tilt", action="store_true",
                        help="Also rebuild the signed-socket exponent and the group mode bound")
    args = parser.parse_args()
    modules = MODULES + (SOCKET_MODULES if args.socket_tilt else ())
    expected = {f"PauliBank.{name}" for name in THEOREMS}
    if args.socket_tilt:
        expected.update(f"PauliSocket.{name}" for name in SOCKET_THEOREMS)
    project = args.lake_project.resolve()
    raw = subprocess.check_output([args.lake, "env", "printenv", "LEAN_PATH"], cwd=project, text=True)
    paths = [(project / item).resolve() for item in raw.strip().split(os.pathsep) if item]
    library = next(path for path in paths if (path / "Mathlib/Tactic.olean").is_file())
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=library, text=True).strip()
    if revision != MATHLIB:
        raise SystemExit(f"Expected mathlib {MATHLIB}, found {revision}")
    core = next(path for path in paths if (path / "Init.olean").is_file())
    lean = core.parents[1] / "bin" / "lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"\bversion 4\.19\.0\b", version):
        raise SystemExit(f"Expected Lean 4.19.0, found {version}")
    print(version, flush=True)
    print(f"mathlib {revision}", flush=True)
    sources = Path(__file__).resolve().parents[1] / "lean"
    reports = set()
    with tempfile.TemporaryDirectory() as build:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([build, *map(str, paths)]))
        for module in modules:
            process = subprocess.run([lean, "--trust=0", "-o", str(Path(build) / f"{module}.olean"),
                                      f"{module}.lean"], cwd=sources, env=env, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(process.stdout, end="", flush=True)
            process.check_returncode()
            if "declaration uses 'sorry'" in process.stdout:
                raise SystemExit(f"Proof placeholder in {module}")
            for name, axioms in re.findall(r"'((?:PauliBank|PauliSocket)\.\w+)' depends on axioms:\s*\[([^\]]*)\]",
                                           process.stdout):
                if {item.strip() for item in axioms.split(",")} != {"propext", "Classical.choice", "Quot.sound"}:
                    raise SystemExit(f"Unexpected axioms for {name}: {axioms}")
                reports.add(name)
    if reports != expected:
        raise SystemExit(f"Expected {sorted(expected)}, received {sorted(reports)}")
    print(f"Rebuilt {len(modules)} modules at trust zero and verified {len(reports)} axiom reports.")


if __name__ == "__main__":
    main()
