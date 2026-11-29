"""Rebuild the positive syndrome comparison at trust zero and replay its literal partitions."""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

from check_lean_robust_decoder import MODULES
from check_positive_wire_contraction_for_the_robust_row_mean import (
    actual_syndromes, gate_tables, literal_coset_partitions,
)
from check_sat_loss_at_five_row_junctions import print_native
from native_reprint_of_robust_matching_losses import reprinted_clauses
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift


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
    "RobustLift.Positive.Native.orbit_weights", "RobustLift.Positive.Native.all_orbits",
    "RobustLift.Positive.Native.fixed_anchor_mass", "RobustLift.Positive.Native.native_mass",
    "RobustLift.Positive.Native.native_partition_comparison", "RobustLift.Positive.Native.native_cold_cap",
    "RobustLift.Positive.Native.orbit_length", "RobustLift.Positive.Native.indexed_truth",
    "RobustLift.Positive.Native.numbered_anchor_eq", "RobustLift.Positive.Native.numbered_partition_comparison",
)
POSITIVE = (
    "RobustSyndromeCharge", "RobustPositiveGate", "RobustSyndromeSection",
    "PositiveSyndromeSum", "RobustSyndromePairing", "RobustSyndromeFiber",
    "RobustPositivePartition", "FiveRowLoss", "IndependentBlockSum", "FiveRowThermal",
    "FiveRowPartition", "RobustNativePositivePartition", "RobustNativeNumbering",
)


def native_addresses(command, directory, env):
    lift = RobustMatchingLift([(-1, -2, -3)], hub_side=13)
    signed = list(lift.signed_rows())
    clauses = tuple(reprinted_clauses(lift))
    positions = {0, len(signed)-1, len(signed)//2}
    for group in lift.first_group:
        positions.update(range(4*group, 4*(group+4)))
    positions = sorted(positions)
    rows = []
    source = ["import RobustNativeNumbering", "open RobustLift"]
    source.append("""
def displayLit (l : FiveRow.Literal Nat) : Int :=
  if l.negative then -(l.site : Int) else (l.site : Int)
def emit (d : FiveRow.Printer) (q0 ordinal : Nat) (r : Signed) : IO Unit := do
  let q := q0+1
  for (clause,j) in (Positive.Native.orbit r).zipIdx do
    let i := 4*ordinal+j
    let idx : Fin (i+1) := ⟨i,Nat.lt_succ_self _⟩
    let source := clause.rename (fun name => (⟨(name-1)%q,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin q))
    for row in FiveRow.block d idx source do
      let numbered := row.rename FiveRow.number
      IO.println s!"{displayLit numbered.first} {displayLit numbered.second} {displayLit numbered.third}"
""")
    for decorated in (False, True):
        anchor, _, blocks = print_native(clauses, decorated)
        assert anchor == 2*lift.fibers+1
        for index in positions:
            literal = signed[index]
            sites = ",".join(str(abs(x)) for x in literal)
            signs = ",".join(str(x < 0).lower() for x in literal)
            printer = "decorated" if decorated else "bare"
            source.append(f"#eval emit .{printer} {anchor-2} {index} ⟨({sites}),({signs})⟩")
            rows.extend(row for block in blocks[4*index:4*index+4] for row in block)
        del blocks
    result = subprocess.run([*command, "--stdin"], cwd=directory, env=env, check=True,
                            input="\n".join(source), text=True, capture_output=True)
    received = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
    assert received == rows
    print(f"Matched {len(rows)} literal numbered micro-rows at {len(positions)} parity positions on both printers.")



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
        native_addresses(command, directory, env)
    slices = actual_syndromes()
    absolute = literal_coset_partitions()
    local = gate_tables()
    assert sum(slices.values()) == 223 and slices[True, True] == 180
    assert absolute == (3072, 9) and local == 262144
    print(f"Matched {local} crossing high-bit assignments.")
    print("Numbered syndrome slices and literal absolute comparisons", slices, absolute)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    verify(parser.parse_args().lean)
